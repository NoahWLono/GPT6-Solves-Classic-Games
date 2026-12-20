"""Negative experiment. Check how a narrow pair can fail a Bellman inequality.

Use a temporary copy of the producer with an explicitly invalid update rule.
Never apply it in the production solver or to a saved certificate.
"""
import os
from pathlib import Path
import shlex
import subprocess
from tempfile import TemporaryDirectory


def run():
    original = Path('src/factor.cpp').read_text()
    guard = 'insist(width<2*bias,"crossed bounds");'
    finish = 'k++;old.swap(nextGrid);return width;'
    if original.count(guard) != 1 or original.count(finish) != 1:
        raise ValueError('update loop changed')
    variant = original.replace(guard, '// Allow crossings in this negative test.')
    variant = variant.replace(finish, '''k++;old.swap(nextGrid);
        if(36<=k && k<=72 && k%12==0)
            for(Size i=0;i<rows;i++)
                for(int j=0;j<16;j++){
                    auto &z=old[i].x[j];
                    z=U(int64_t(z)+(int64_t(nextGrid[i].x[j])-z)*43/100);
                }
        return width;''')
    env = dict(os.environ, OMP_NUM_THREADS='1')
    with TemporaryDirectory(dir='build') as tmp:
        cpp, exe, out = (str(Path(tmp)/s) for s in ('mix.cpp','mix','bad'))
        Path(cpp).write_text(variant)
        subprocess.run([*shlex.split(env.get('CXX','g++')), '-std=c++20', '-O3', '-fopenmp',
                        '-mavx512f', '-Isrc', cpp, '-o', exe], check=True, env=env)
        result = subprocess.run([exe, '3', out, '148'], capture_output=True,
                                check=True, text=True, env=env)
        print(result.stderr.splitlines()[-1])
        result = subprocess.run(['build/check_factor', '3', out], stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT, text=True, env=env)
        print(result.stdout, end='')
        for expected in ('maxWidth=25/134217728 errors=604453 updateErrors=0','invalid bounds'):
            if not result.returncode or expected not in result.stdout:
                raise ValueError('rejection was not reproduced')
        print('Reproduced the expected rejection.')


if __name__ == '__main__':
    run()
