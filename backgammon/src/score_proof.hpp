// Inserted in chapters_audit after Table. Compute *policy* expressions,
// not Bellman values. The barriers enclose this policy profile separately.
// Substitution follows finite identities. Cycles are allowed to remain unknown.
struct Algebra {
    const Table& db;
    // Coefficients on 1 and on earlier fresh-opening values.
    using Form=vector<pair<int,Wide>>;
    static constexpr Wide grid=Wide(4738381338321616896LL); // 36^12
    static constexpr Wide scale=grid*unit;
    vector<int> memo;
    deque<Form> forms;
    I problems=0,proved=0,unknown=0,dominance=0,sharper=0;
    map<int,I> failures;
    explicit Algebra(const Table& t):db(t),memo(t.data.size()) {}
    static Form constant(Wide n){
        if(n==0)return {};
        return {{0,n}};
    }
    static bool add(Form& f,const Form& g,I k){
        for(auto [id,n]:g){
            if(__builtin_mul_overflow(n,Wide(k),&n))return false;
            auto it=lower_bound(f.begin(),f.end(),id,[](auto& a,int key){return a.first<key;});
            if(it==f.end()||it->first!=id)f.insert(it,{id,n});
            else {
                if(__builtin_add_overflow(it->second,n,&it->second))return false;
                if(it->second==0)f.erase(it);
            }
        }
        return true;
    }
    Form award(int code)const{
        auto v=db.pay(code);
        if(v.lo==v.hi)return constant(grid*v.lo);
        int j=db.laws[code].other;
        return {{min(code,j),code<j?scale:-scale}};
    }
    struct Row {
        int picks[21];
        Range sum;
    };
    Row policy(int t,int id)const{
        Row q{};
        int m=db.m,field=db.laws[t].other;
        auto a=db.men[id/m],b=db.men[id%m];
        int p=0;
        for(int d=1;d<=6;d++)for(int e=1;e<=d;e++){
            auto z=db.walker.legal(a,b,d,e);
            int x=z.ends[0];auto r=db.row(x)[field];
            for(int i=1;i<z.count;i++){
                int y=z.ends[i];auto s=db.row(y)[field];
                if(s.hi<r.hi||(s.hi==r.hi&&y<x))x=y;
                r.lo=min(r.lo,s.lo);
                r.hi=min(r.hi,s.hi);
            }
            q.picks[p++]=x;
            int w=d==e?1:2;
            q.sum.lo-=w*r.hi;q.sum.hi-=w*r.lo;
        }
        return q;
    }
    bool take(int t,int id)const{
        auto law=db.laws[t];
        auto p=db.pay(law.win[0]),a=db.row(id)[law.accept];
        I h=db.rate*a.hi;
        return h<p.hi||(h==p.hi&&db.rate*a.lo<=p.lo);
    }
    bool offer(int t,int id,Range r)const{
        auto law=db.laws[t];
        if(!law.accept)return false;
        auto p=db.pay(law.win[0]),a=db.row(id)[law.accept];
        Wide l=Wide(36)*min(p.lo,db.rate*a.lo);
        Wide h=Wide(36)*min(p.hi,db.rate*a.hi);
        if(db.rate==1&&h>r.lo&&l>=Wide(36)*db.row(id)[t].lo)return true;
        return l>r.lo||(l==r.lo&&h>r.hi);
    }
    bool taken(Form& f,int t,int id,int depth){
        auto a=value(db.laws[t].accept,id,depth+1);
        return a&&add(f,*a,db.rate);
    }
    bool doubled(Form& f,int t,int id,int depth){
        if(take(t,id))return taken(f,t,id,depth);
        f=award(db.laws[t].win[0]);
        return true;
    }
    bool rolling(Form& f,int t,const Row& q,int depth){
        int j=db.laws[t].other,p=0;
        for(int d=1;d<=6;d++)for(int e=1;e<=d;e++){
            auto a=value(j,q.picks[p++],depth+1);
            if(!a||!add(f,*a,d==e?-1:-2))return false;
        }
        for(auto& w:f){
            if(w.second%36)return false;
            w.second/=36;
        }
        return true;
    }
    const Form* value(int t,int id,int depth=0){
        int& code=memo[size_t(id)*db.stride+t];
        if(code!=0)return code<0?nullptr:&forms[code-1];
        if(depth>64)return nullptr;
        code=-1;
        Form f;
        auto v=db.fixed(t,id);
        if(v.lo==v.hi)f=constant(grid*v.lo);
        else if(id<3){
            auto w=award(db.laws[db.laws[t].other].win[id]);
            if(!add(f,w,-1))return nullptr;
        }else{
            Row q=policy(t,id);
            if(offer(t,id,q.sum)){
                if(!doubled(f,t,id,depth))return nullptr;
            }else if(!rolling(f,t,q,depth))return nullptr;
        }
        require(forms.size()<2147483646,"form index");
        forms.push_back(std::move(f));
        code=int(forms.size());
        return &forms.back();
    }
    // Compare two finite expansions together. Identical unresolved children
    // cancel, including occurrences of a cyclic continuation. An unresolved
    // term can never be discarded just because further recursion is costly.
    struct Identity {
        Algebra& alg;
        const Table& tab;
        using Bag=map<pair<int,int>,Wide>;
        Bag work;
        Form base;
        explicit Identity(Algebra& a):alg(a),tab(a.db){}
        bool append(Form& f,Wide q){
            // q / grid is the multiplier on a form already in 'scale' units.
            I rem=I(q%grid);
            I g=gcd(rem,I(grid));
            I d=I(grid)/g;
            Wide k=q/g;
            for(auto& w:f){
                if(w.second%d!=0)return false;
                if(__builtin_mul_overflow(w.second/d,k,&w.second))return false;
            }
            return add(base,f,1);
        }
        bool put(int t,int id,Wide q){
            if(!q)return true;
            auto k=make_pair(t,id);
            Wide& old=work[k];
            if(__builtin_add_overflow(old,q,&old))return false;
            if(!old)work.erase(k);
            return true;
        }
        bool roll(int t,const Row& row,Wide q){
            if(q%36!=0)return false;
            int j=tab.laws[t].other,p=0;
            for(int d=1;d<=6;d++)for(int e=1;e<=d;e++)
                if(!put(j,row.picks[p++],-(q/36)*(d==e?1:2)))return false;
            return true;
        }
        bool pass(int t,Wide q){
            auto f=alg.award(tab.laws[t].win[0]);
            return append(f,q);
        }
        bool accept(int t,int id,Wide q){
            Wide k;
            return !__builtin_mul_overflow(q,Wide(tab.rate),&k)&&put(tab.laws[t].accept,id,k);
        }
        bool price(int t,int id,Wide q){
            return alg.take(t,id)?accept(t,id,q):pass(t,q);
        }
        // Synchronous roll depth. A take changes rights but consumes no
        // turn, so both worlds can then share the very same continuation.
        bool takenRoll(int t,int id,Wide q){
            Wide w;
            if(__builtin_mul_overflow(q,Wide(tab.rate),&w))return false;
            int j=tab.laws[t].accept;
            auto f=alg.value(j,id);
            if(f){Form x=*f;return append(x,w);}
            return roll(j,alg.policy(j,id),w);
        }
        bool step(int t,int id,Wide q){
            auto f=alg.value(t,id);
            if(f){
                Form x=*f;
                return append(x,q);
            }
            if(id<3)return false;
            auto row=alg.policy(t,id);
            if(alg.offer(t,id,row.sum))
                return alg.take(t,id)?takenRoll(t,id,q):pass(t,q);
            return roll(t,row,q);
        }
        bool clear(){
            int todo=4096;
            while(!work.empty()){
                if(work.size()>size_t(todo))return false;
                Bag wave;
                wave.swap(work);
                for(auto [where,q]:wave)
                    if(--todo<0||!step(where.first,where.second,q))return false;
            }
            return base.empty();
        }
    };
    bool local(int i,int x,int y,string_view gate){
        Identity z(*this);
        if(gate=="checker")return z.put(i,x,grid)&&z.put(i,y,-grid)&&z.clear();
        if(gate=="response")return z.pass(i,grid)&&z.accept(i,x,-grid)&&z.clear();
        bool ok=take(i,x)?z.takenRoll(i,x,grid):z.pass(i,grid);
        return ok&&z.roll(i,policy(i,x),-grid)&&z.clear();
    }
    void prove(const Form* a,const Form* b,int t,int x,int y,const char* gate){
        if(a&&b&&*a==*b){++proved;return;}
        if(local(t,x,y,gate)){++proved;return;}
        if(!a||!b)++unknown;
        ++problems;
        if(++failures[t]<=12)
            cerr<<"unsettled "<<gate<<" t="<<t<<" x="<<x<<" y="<<y<<" missing="<<(!a)<<(!b)<<"\n";
    }
    void compare(int i,int x,int y){
        auto a=value(i,x);auto b=value(i,y);
        prove(a,b,i,x,y,"checker");
    }
    void reply(int i,int id){
        auto f=award(db.laws[i].win[0]);Form g;
        prove(&f,taken(g,i,id,0)?&g:nullptr,i,id,0,"response");
    }
    // In matches with no opposing offer now or after a take, the
    // accepted game is an upper barrier if its terminal rewards weakly
    // favor the offerer. This check applies only to a chosen double.
    bool accepts_upper(int t,int id)const{
        auto x=db.laws[t];
        if(db.rate!=1||!x.accept)return false;
        auto y=db.laws[x.accept];
        auto r=db.laws[x.other],s=db.laws[y.other];
        if(r.accept||y.accept||s.accept)return false;
        auto le=[&](int u,int v){return u==v||db.pay(u).hi<=db.pay(v).lo;};
        for(int g=0;g<3;g++){
            if(!le(x.win[g],y.win[g])||!le(s.win[g],r.win[g]))return false;
        }
        // A pass barrier works as well if a single is the largest
        // legal win. A checker already off can never return to play.
        if(db.row(id)[x.accept].hi<=db.pay(x.win[0]).lo)return true;
        if(db.men[id%db.m].count[0]&&r.win[0]==-1&&r.win[1]==-1&&r.win[2]==-1)return true;
        return false;
    }
    void cube(int i,int id){
        auto q=policy(i,id);
        if(offer(i,id,q.sum)&&accepts_upper(i,id)){++dominance;return;}
        Form f,g;
        bool x=rolling(f,i,q,0),y=doubled(g,i,id,0);
        prove(x?&f:nullptr,y?&g:nullptr,i,id,0,"offer");
    }
};
