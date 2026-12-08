// SPDX-License-Identifier: MIT
// Independent finite tests on raw graph vertices; no Lean code is used.
import assert from 'node:assert/strict';

const bit = (i) => 1 << i;
function pop(v) {
  let n = 0;
  while (v) { v &= v - 1; n++; }
  return n;
}
function choose(n, k) {
  if (n < 0 || k < 0 || k > n) return 0;
  k = Math.min(k, n-k);
  let c = 1;
  for (let j = 1; j <= k; j++) c = c * (n - j + 1) / j;
  return c;
}

function spider(lengths) {
  const arms = [];
  let n = 1;
  for (const length of lengths) {
    arms.push(Array.from({length}, () => n++));
  }
  assert(n < 31, 'fixture must fit signed 32-bit bitsets');
  const adj = new Uint32Array(n);
  for (const path of arms) {
    let v = 0;
    for (const w of path) {
      adj[v] |= bit(w);
      adj[w] |= bit(v);
      v = w;
    }
  }
  return {arms, adj, all: bit(n)-1, n};
}
const copies = (count, value) => Array(count).fill(value);
const spec = (h, p, q) => [...copies(h, 2), ...copies(p, 3), ...copies(q, 4)];
const leaf = (path) => path.at(-1);

function sets(G, r, allowed = G.all) {
  assert(r === null || (Number.isInteger(r) && r >= 0));
  const result = [];
  const recur = (remaining, used, left) => {
    if (left === 0 || (left === null && remaining === 0)) { result.push(used); return; }
    if (!remaining || (left !== null && pop(remaining) < left)) return;
    const b = remaining & -remaining;
    const v = 31 - Math.clz32(b);
    const rest = remaining ^ b;
    recur(rest, used, left);
    recur(rest & ~G.adj[v], used | b, left === null ? null : left - 1);
  };
  recur(allowed, 0, r);
  return result;
}

function isIndependent(G, mask) {
  for (let bits = mask; bits; bits &= bits - 1) {
    const v = 31 - Math.clz32(bits & -bits);
    if (G.adj[v] & mask) return false;
  }
  return true;
}
function maxIndependentMin(G) {
  let minimum = Infinity;
  for (const s of sets(G, null)) {
    let covered = s;
    for (let b = s; b; b &= b-1) covered |= G.adj[31 - Math.clz32(b & -b)];
    if (covered === G.all) minimum = Math.min(minimum, pop(s));
  }
  return minimum;
}
function checkFamily(G, family, rank, allowed = G.all) {
  assert.equal(new Set(family).size, family.length);
  for (let i=0;i<family.length;i++) {
    const s = family[i];
    assert.equal(s & ~allowed, 0);
    assert.equal(pop(s), rank);
    assert(isIndependent(G,s));
    for (let j=0;j<i;j++) assert((s & family[j]) !== 0, 'disjoint family members');
  }
}
function starSize(family, v) {
  let count = 0;
  const b = bit(v);
  for (const s of family) if (s & b) count++;
  return count;
}
function starParts(family, v) {
  const counts=[0,0];
  for (const s of family) if (s & bit(v)) counts[s&1]++;
  return counts;
}
function random(seed) {
  return () => {
    seed ^= seed << 13;
    seed ^= seed >>> 17;
    seed ^= seed << 5;
    return seed >>> 0;
  };
}
function shuffled(array,rng) {
  const list = [...array];
  for (let i=list.length-1;i>0;i--) {
    const j=rng() % (i+1);
    [list[i],list[j]]=[list[j],list[i]];
  }
  return list;
}
function greedyFamily(order, take = () => true) {
  const out=[];
  for (const s of order) if (take(s) && out.every(t => (s & t) !== 0)) out.push(s);
  return out;
}

// A deterministic maximum-clique search with certified upper bounds from a
// greedy proper coloring of the intersection graph. Only small cases enter it.
function exactMaximum(family, initialLowerBound) {
  assert(family.length <= 145);
  let calls=0, best=initialLowerBound;
  const clique = (candidates, size) => {
    assert(++calls < 150000, 'small exact search exhausted the explicit node budget');
    const order=[], colors=[];
    let uncolored=candidates;
    for (let color=1;uncolored.length;color++) {
      const cls=[], next=[];
      for (const v of uncolored) {
        if (cls.some((u)=>(u&v)!==0)) next.push(v);
        else { cls.push(v); order.push(v); colors.push(color); }
      }
      uncolored=next;
    }
    for (let i=order.length-1;i>=0;i--) {
      if (size+colors[i]<=best) return;
      const v=order[i];
      const next=order.slice(0,i).filter((u)=>(u&v)!==0);
      if (!next.length) best=Math.max(best,size+1);
      else clique(next,size+1);
    }
  };
  clique(family,0);
  return best;
}

function shorten(family, leafV, pre, inner) {
  const l=bit(leafV), v=bit(pre), u=bit(inner);
  const images=new Map(), trace=[];
  let excluded=0, collisions=0;
  for (const s of family) {
    if ((s & (l|u)) === (l|u)) {
      trace.push(s ^ l);
      excluded++;
    } else {
      const x=s&l ? (s^l)|v : s;
      const hits=(images.get(x)??0)+1;
      assert(hits<=2);
      if (hits===2) {
        assert(x&v);
        trace.push(x^v);
        collisions++;
      }
      images.set(x,hits);
    }
  }
  return {b:[...images.keys()], c:trace, excluded, collisions};
}
function starShorten(G, v, leafV, pre, rank) {
  const l=bit(leafV), p=bit(pre);
  const r0=sets(G,rank,G.all^l), r1=sets(G,rank-1,G.all^(l|p));
  assert.equal(starSize(sets(G,rank),v),starSize(r0,v)+starSize(r1,v));
}

function projectBase(G, s) {
  let out=0;
  const rooted=s&1;
  for (const path of G.arms) {
    if (path.length===2) {
      out |= s&bit(path[1]);
    } else {
      assert.equal(path.length,3);
      out |= s&bit(path[2]);
      if (s&bit(path[rooted ? 1 : 0])) out |= bit(path[0]);
    }
  }
  return out;
}
function baseGround(G) {
  let pairs=0, singles=0;
  for (const path of G.arms) {
    if (path.length===2) singles |= bit(path[1]);
    else pairs |= bit(path[0])|bit(path[2]);
  }
  return {pairs,singles,all:pairs|singles};
}
function doubles(G, P) {
  let d=0;
  for (const path of G.arms) {
    if (path.length!==3) continue;
    const mask=bit(path[0])|bit(path[2]);
    if ((P&mask)===mask) d++;
  }
  return d;
}
function weight3(M, k, d, r) {
  return choose(M-k+d,r-k) + (k===r-1 && d===0 ? 1 : 0);
}
function weight5(h, M, k, d, r) {
  let w=0;
  for (let b=0;b<=h;b++) w += choose(h,b)*weight3(M,k+b,d,r);
  return w;
}
function* submasks(mask) {
  for (let p=mask;;p=(p-1)&mask) {
    yield p;
    if (!p) break;
  }
}

function shiftFamily(family, image) {
  const members=new Set(family);
  const out=family.map(s=>{
    const t=image(s);
    return t===null || members.has(t) ? s : t;
  });
  assert.equal(new Set(out).size,family.length);
  return out;
}
function projectedMeet(family) {
  for (let i=0;i<family.length;i++) {
    assert(family[i]!==0,'projected member must not be empty');
    for(let j=0;j<i;j++) assert(family[i]&family[j],'projected members must intersect');
  }
}
function baseCompression(G, original, r) {
  const {pairs,singles}=baseGround(G);
  let F=original;
  const leafMoves=G.arms.map(path=> {
    const l=bit(leaf(path)), v=bit(path.at(-2));
    return s=>s&v ? (s^v)|l : null;
  });
  const rootMoves=G.arms.map(path=>{
    const l=bit(leaf(path)), a=bit(path[0]), b=bit(path[1]);
    return s=>!(s&1)||(s&l) ? null :
      path.length===3&&(s&b) ? (s^(1|b))|a|l : (s^1)|l;
  });
  const close=(input, moveList, sign, measure)=>{
    let group=input, moves=0;
    for(;;) {
      let result=null;
      for(const move of moveList) {
        const test=shiftFamily(group,move);
        if(test.some((s,i)=>s!==group[i])) {result=test; break;}
      }
      if(result===null) return [group,moves];
      const score=group.reduce((n,s)=>n+measure(s),0);
      const next=result.reduce((n,s)=>n+measure(s),0);
      assert((next-score)*sign>0);
      assert(++moves<10000,'compression test hit explicit step cap');
      group=result;
    }
  };
  const leafMask=G.arms.reduce((m,p)=>m|bit(leaf(p)),0);
  [F]=close(F,[...leafMoves,...rootMoves],1,s=>pop(s&leafMask));
  checkFamily(G,F,r);
  let remainingMask=G.all^1;
  for(const path of G.arms) if(path.length===2) remainingMask^=bit(path[0]);
  projectedMeet(F.map(s=>s&remainingMask));
  const finished=[];
  const projectPartial=s=>{
    let ret=s&remainingMask;
    if(s&1) for(const [a,b] of finished) if(s&b) ret|=a;
    return ret;
  };
  for (const path of G.arms) {
    if(path.length!==3) continue;
    const a=bit(path[0]), b=bit(path[1]);
    F=shiftFamily(F,s=>!(s&1)&&(s&b)?(s^b)|a:null);
    finished.push([a,b]);
    remainingMask^=b;
    checkFamily(G,F,r);
    projectedMeet(F.map(projectPartial));
  }
  assert.deepEqual(F.map(projectPartial),F.map(s=>projectBase(G,s)));
  const before=[...new Set(F.map(projectPartial))];
  const weight=s=>weight3(G.arms.length,pop(s),doubles(G,s),r);
  const cert=before.reduce((n,s)=>n+weight(s),0);
  assert(cert>=F.length);
  const singleBits=[...submasks(singles)].filter(s=>pop(s)===1);
  const pairBits=[...submasks(pairs)].filter(s=>pop(s)===1);
  const moves=singleBits.flatMap(u=>pairBits.map(v=>s=>(s&u)&&!(s&v)?(s^u)|v:null));
  const [after]=close(before,moves,-1,s=>pop(s&singles));
  projectedMeet(after);
  projectedMeet(after.map(s=>s&pairs));
  assert(after.reduce((n,s)=>n+weight(s),0)>=cert);
}

function controls() {
  let maximumChecks=0, minimumChecks=0, recurrenceChecks=0, shorteningChecks=0;
  let projectionChecks=0, collisionSteps=0, excludedSteps=0, fibres3=0, fibres5=0, monotoneSteps=0;
  const rng=random(0xd52a304b);

  for (let p=1;p<=3;p++) for (let q=1;p+q<=4;q++) {
    const G=spider(spec(0,p,q));
    const z=leaf(G.arms[0]);
    assert.equal(maxIndependentMin(G),p+q+1);
    minimumChecks++;
    for (let r=1;2*r<=p+q+1;r++) {
      const all=sets(G,r);
      const star=starSize(all,z);
      assert.equal(exactMaximum(all,star),star);
      maximumChecks++;
    }
  }
  for (let h=0;h<=1;h++) for (let p=1;p<=3;p++) for (let q=1;q<=2;q++) {
    const G=spider(spec(h,p,q));
    const z=leaf(G.arms[h]);
    const [a,u,v,l]=G.arms.at(-1);
    assert.equal(G.adj[l],bit(v));
    assert.equal(G.adj[v],bit(l)|bit(u));
    assert.notEqual(a,z);
    for (let r=2;r<=4;r++) {
      const all=sets(G,r);
      starShorten(G,z,l,v,r);
      recurrenceChecks++;
      const exercises=[
        all.filter(s=>s&bit(z)),
        all.filter(s=>s&bit(u)),
        all.filter(s=>s&bit(l)),
        all.filter(s=>s&1),
      ];
      for (let t=0;t<10;t++) {
        const order=shuffled(all,rng);
        const first=order[0];
        exercises.push(greedyFamily(order,s=>first!==undefined&&(s&first)!==0&&rng()%7!==0));
      }
      for (const F of exercises) {
        checkFamily(G,F,r);
        const {b,c,excluded,collisions}=shorten(F,l,v,u);
        checkFamily(G,b,r,G.all^bit(l));
        checkFamily(G,c,r-1,G.all^(bit(l)|bit(v)));
        assert.equal(F.length,b.length+c.length);
        collisionSteps+=collisions;
        excludedSteps+=excluded;
        shorteningChecks++;
      }
    }
  }
  assert(collisionSteps>0 && excludedSteps>0, 'fixture covers both trace causes');

  for (let h=0;h<=3;h++) for (let p=1;p<=4;p++) {
    const G=spider(spec(h,p,0));
    const {pairs,singles,all:ground}=baseGround(G);
    for (let r=0;r<=Math.min(h+2*p+1,6);r++) {
      const raw=sets(G,r);
      if (r>=1 && 2*r<=p+1) {
        const z=leaf(G.arms[h]);
        const families=[raw.filter(s=>s&bit(z)),raw.filter(s=>s&1)];
        for (let t=0;t<6;t++) families.push(greedyFamily(shuffled(raw,rng)));
        for (const f of families) {
          checkFamily(G,f,r);
          baseCompression(G,f,r);
          projectionChecks++;
        }
      }
      const full=new Map(), reduced=new Map();
      for (const s of raw) {
        const P=projectBase(G,s), Q=P&pairs;
        full.set(P,(full.get(P)??0)+1);
        reduced.set(Q,(reduced.get(Q)??0)+1);
      }
      for (const P of submasks(ground)) {
        const k=pop(P), d=doubles(G,P);
        const w=weight3(G.arms.length,k,d,r);
        assert.equal(full.get(P)??0,w);
        fibres3++;
        // Within the eligible rank-uniform slice, each singleton-to-paired
        // replacement must weakly increase the exact weight.
        if (k>r) continue;
        for (let us=P&singles;us;us&=us-1) {
          const u=us&-us;
          for (let vs=pairs&~P;vs;vs&=vs-1) {
            const v=vs&-vs, next=(P^u)|v;
            assert(weight3(G.arms.length,k,doubles(G,next),r)>=w);
            monotoneSteps++;
          }
        }
      }
      for (const Q of submasks(pairs)) {
        assert.equal(reduced.get(Q)??0,weight5(h,G.arms.length,pop(Q),doubles(G,Q),r));
        fibres5++;
      }
      const z=bit(leaf(G.arms[h]));
      let count=0;
      for (const Q of submasks(pairs)) if (Q&z) count+=weight5(h,G.arms.length,pop(Q),doubles(G,Q),r);
      assert.equal(count,starSize(raw,leaf(G.arms[h])));
    }
  }

  const critical=spider(spec(0,3,4));
  const all=sets(critical,4);
  const l3=leaf(critical.arms[0]), l4=leaf(critical.arms[3]);
  assert.deepEqual(starParts(all,l3),[1445,110]);
  assert.deepEqual(starParts(all,l4),[1444,111]);
  for (let v=0;v<critical.n;v++) assert(starSize(all,v)<=1555);
  assert.equal(starSize(all,l3),1555);
  assert.equal(starSize(all,l4),1555);
  console.log('Critical p=3,q=4,r=4: leaf stars 1445+110 and 1444+111 both 1555.');
  console.log('Raw graph: '+minimumChecks+' minimum maximal ranks, '+maximumChecks+' exact intersecting maxima, '+recurrenceChecks+' star recurrences, '+shorteningChecks+' shortening controls ('+collisionSteps+' double-source traces, '+excludedSteps+' excluded-source traces).');
  console.log('Mixed base: '+fibres3+' exact (3) fibres, '+fibres5+' exact (5) fibres, '+monotoneSteps+' weight-monotonicity comparisons, '+projectionChecks+' full projected-compression checks.');
}

function outOfRange() {
  const p=1,q=2,r=5, G=spider(spec(0,p,q));
  assert(2*r>p+q+1);
  const all=sets(G,r);
  const leaves=G.arms.reduce((m,a)=>m|bit(leaf(a)),0);
  // Any two 2-subsets of the three leaves intersect, independently of
  // which additional vertices the raw rank-five sets contain.
  const witness=all.filter(s=>pop(s&leaves)>=2);
  assert.equal(witness.length,43);
  checkFamily(G,witness,r);
  assert.equal(witness.reduce((a,b)=>a&b),0);
  const bound=starSize(all,leaf(G.arms[0]));
  assert.equal(bound,39);
  assert(witness.length>bound);
  console.log('Outside-range example: p=1,q=2,r=5; the family containing at least two leaves has 43 sets vs fixed 3-arm leaf star 39.');
}
controls();
outOfRange();
console.log('PASS: independent mixed-spider enumeration.');
