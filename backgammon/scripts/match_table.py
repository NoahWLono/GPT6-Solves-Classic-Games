"""Export rational bounds for each match opening, in points-away coordinates."""
import csv
from contextlib import closing
from fractions import Fraction
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'src'))
from score_query import S,Scores


def export(folder,out):
    with closing(Scores(folder)) as table:
        if table.mode!='match':
            raise ValueError('requires a match chart')
        writer=csv.writer(out,lineterminator='\n')
        writer.writerow(['away','other_away','crawford_used','table','lower','upper','approx'])
        for (a,b,u,c,o),t in sorted(table.ids.items()):
            if o!=0 or c!=1:continue
            x,y=table.fresh(t)
            lo,hi=Fraction(x+S,2*S),Fraction(y+S,2*S)
            if not 0<=lo<=hi<=1:raise ValueError('invalid bounds')
            writer.writerow([a,b,u,t,lo,hi,format(float((lo+hi)/2),'.12f')])


if __name__=='__main__':
    export(sys.argv[1],sys.stdout)
