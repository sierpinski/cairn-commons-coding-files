import sys
n=int(sys.argv[1]);S=set()
L=(n*(n-1)*(n-2)//6+7)//8
for f in sys.argv[3:]:
    d=open(f,'rb').read(); S|={d[i:i+L] for i in range(0,len(d),L)}
open(sys.argv[2],'wb').write(b''.join(sorted(S)));print('n',n,'merged classes',len(S))
