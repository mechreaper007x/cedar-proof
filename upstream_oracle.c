#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <stdlib.h>
int cedar_call(uint8_t *,size_t,uint8_t *);
int main(int argc,char **argv) {
    assert(argc==2 || (argc==3 && (!strcmp(argv[1],"twice") || !strcmp(argv[1],"forwarded"))));
    uint8_t ret=0;
    if(strcmp(argv[1],"minimum")) {
        uint8_t sentinel=42;
        int expected=argc==3 ? atoi(argv[2]) : !strcmp(argv[1],"dev") ? 1 : 3;
        assert(cedar_call(&sentinel,0,&ret) && ret==expected && sentinel==42);
        assert(!cedar_call(&sentinel,1,&ret));
        printf("Compared upstream %s return value\n",argv[1]);
        return 0;
    }
    for(unsigned a=0;a<256;a++) for(unsigned b=0;b<256;b++) {
        uint8_t slots[]={(uint8_t)a,(uint8_t)b};
        assert(cedar_call(slots,2,&ret));
        assert(ret==(a<b?a:b));
        assert(slots[0]==a && slots[1]==b);
    }
    puts("Compared upstream at_most on 65536 inputs");
}
