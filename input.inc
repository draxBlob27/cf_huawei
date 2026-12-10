// Input decimals have at most three fractional digits and no exponents or signs.
class Input {
    static constexpr int capacity=1<<16;
    unsigned char data[capacity];int at=0,end=0;
    int byte(){
        if(at==end){end=fread(data,1,capacity,stdin);at=0;if(end==0)return -1;}
        return data[at++];
    }
    int start(){int c;do{c=byte();}while(c>=0 && c<=32);return c;}
public:
    long long integer(){
        int c=start();long long value=0;
        while(c>='0'&&c<='9'){value=10*value+c-'0';c=byte();}
        return value;
    }
    double decimal(){
        int c=start(),v=0;
        while(c>='0'&&c<='9'){v=10*v+c-'0';c=byte();}
        if(c!='.')return v;
        int frac=0,power=1;
        for(c=byte();c>='0'&&c<='9';c=byte()){frac=10*frac+c-'0';power*=10;}
        return v+double(frac)/power;
    }
};
