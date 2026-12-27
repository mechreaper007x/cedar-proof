#include <assert.h>
#include <stdint.h>
#include <stddef.h>
#include <stdio.h>
int cedar_call(uint8_t *,size_t,uint8_t *);
int main(void) {
    unsigned checked=0;
    for(int a=0;a<2;a++)
    for(int load=0;load<256;load++)
    for(int cap=0;cap<256;cap++) {
        uint8_t in[]={(uint8_t)a,(uint8_t)load,(uint8_t)cap}, ret=77;
        int ok=cedar_call(in,3,&ret);
        int accepted=!a && load<cap;
        assert(ok==(load<=cap));
        assert(ret==(ok ? accepted : 77));
        assert(in[0]==(a||accepted) && in[1]==load+accepted && in[2]==cap);
        if(ok) {
            assert(cedar_call(in,3,&ret) && ret==0);
            assert(in[0]==(a||accepted) && in[1]==load+accepted && in[2]==cap);
        }
        ++checked;
    }
    uint8_t args[]={2,0,3},out=99;
    assert(!cedar_call(args,3,&out));
    assert(!cedar_call(args,2,&out));
    args[0]=0;
    assert(!cedar_call(args,3,args));
    printf("Compared %u inputs, including repeat calls\n",checked);
}
