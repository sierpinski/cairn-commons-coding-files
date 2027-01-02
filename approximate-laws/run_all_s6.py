"""Reproduce everything. Needs g++ (C++17), Python 3, numpy; 2 cores, about 3 GB RAM.
  python3 run_all.py            full check (both parts)
  python3 run_all.py --search   part 1 only: word, control, main search for lengths 1..37
  python3 run_all.py --second   part 2 only: second program, lengths <= 37
  python3 run_all.py --quick    PARTIAL check of both parts: main search <= 33, second program <= 29; does NOT cover the claim"""
import subprocess,sys,time,re,resource
quick='--quick' in sys.argv; p1='--second' not in sys.argv; p2='--search' not in sys.argv; ok=True; t0=time.time()
def sh(c):
    r=subprocess.run(c,shell=True,capture_output=True,text=True)
    if r.returncode: print(r.stdout,r.stderr); sys.exit('command failed: '+c)
    return r.stdout
def chk(name,got,exp):
    global ok; g=got==exp; ok&=g
    print(f"[{'PASS' if g else 'FAIL'}] {name}\n       got {got}\n       expected {exp}   ({time.time()-t0:.0f}s)",flush=True)
sols=lambda out:{int(a):int(b) for a,b in re.findall(r'L=(\d+) solutions=(\d+)',out)}
for p in('search','indep6'): sh(f'g++ -std=c++17 -O3 -march=native -pthread {p}.cpp -o {p}')
if p1:
    chk('word vanishes on all pairs',sh('python3 check38_s6.py').split()[-4:],['pairs','518400','failures','0'])
    o=sh('python3 gen.py S6'); print('      ',o.strip()); chk('orbits of size 1440',re.search(r'\(1440, (\d+)\)',o)[1],'309')
    sh('python3 gen.py S4'); L0=open('S4.txt').read().split('\n',1); h=L0[0].split(); h[2]='200'
    open('S4_control.txt','w').write(' '.join(h)+'\n'+L0[1]); mine={}
    for L in range(2,10): mine.update(sols(sh(f'./search S4_control.txt {L} {L} 64 all')))
    br=dict(eval(re.search(r'words (\[.*?\])',sh('python3 brute_force_control.py 4 200 9'))[1]))
    chk('control S_4, 200 failures allowed: counts for lengths 2..9',mine,{L:br.get(L,0) for L in range(2,10)})
    top=33 if quick else 37
    o=sh(f'./search S6.txt 1 {top}'); print(o)
    chk(f'search: number of solutions for lengths 1..{top}',sols(o),{L:0 for L in range(1,top+1)})
if p2:
    m=14 if quick else 18
    for s in range(4):
        o=sh(f'./indep6 {m} 32 {1 if quick else 4} 2027 777 {s}'); print(o)
        chk(f'second program, set {s}, all lengths <= {2*m+1}: coincidences',re.findall(r'within: (\d+), between: (\d+)',o),[('0','0')])
print('peak memory of a child process: %.1f GB'%(resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss/1e6))
print('ALL PASS' if ok else 'SOMETHING FAILED','(PARTIAL: does not cover the claim)' if quick else '(part 1 and part 2)' if p1 and p2 else '(part 1 only)' if p1 else '(part 2 only)')
