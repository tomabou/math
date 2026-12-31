import Rank2.OnlineInner.Six
import Rank2.Internal.FlatSpeed

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineInner
open Online Internal Internal.Frag
variable {m d k L c a b : ℕ} {A B : Wire}


@[macro_inline] def twoEC {p q : Code A B} (e : EC p permit a) (f : EC q permit b)
    (i : Fin 2) : EC (![p,q] i) permit (a+b) := by
  refine Fin.cases (e.up (by omega)) (fun x => ?_) i
  exact Fin.cases (f.up (by omega)) (fun x => Fin.elim0 x) x

@[macro_inline] def fourEC {p q r s : Code A B} {u v : ℕ}
    (e : EC p permit a) (f : EC q permit b) (g : EC r permit u) (h : EC s permit v)
    (i : Fin 4) : EC (![p,q,r,s] i) permit (a+b+u+v) := by
  refine Fin.cases (e.up (by omega)) (fun x => ?_) i
  refine Fin.cases (f.up (by omega)) (fun y => ?_) x
  refine Fin.cases (g.up (by omega)) (fun z => ?_) y
  exact Fin.cases (h.up (by omega)) (fun x => Fin.elim0 x) z

@[macro_inline] def dataEC {M : Code A (Face m)} {l : Code A (Layout m)}
    {σ : Fin k → SiteAddr A m} {u : ℕ}
    (e : EC M permit u) (f : EC l permit a) (g : ∀ i, EC (σ i) permit b)
    (h : u+a+b+16 ≤ permit) :
    EC (Read.data (Read.dense M) l σ) permit 32 := by
  emit_ec [e,f,g]

@[macro_inline] def sampleEC {M : Code A (Face m)} {l : Code A (Layout m)}
    {σ : Fin k → SiteAddr A m} {p : Code A (Point d)} {u v : ℕ}
    (e : EC M permit u) (f : EC l permit a) (g : ∀ i, EC (σ i) permit b)
    (t : EC p permit v) (hd : 6 ≤ d) (h : u+a+b+v+16 ≤ permit) :
    EC (Read.sample (Read.dense M) l σ p hd) permit 48 := by
  emit_ec [e,f,g,t,@dataEC]

@[macro_inline] def scatterEC {σ : Fin k → SiteAddr A m} {p : Code A (Point k)}
    (g : ∀ i, EC (σ i) permit b) (e : EC p permit a)
    (h : a+b+32 ≤ permit) : EC (Read.scatter σ p) permit 4 := by
  emit_ec [g,e,@EC.totalOrd]

def testEC (k : ℕ) : EC (Read.test k) permit 0 := by
  emit_ec [@EC.allTests,@acceptsEC]

def inspectTwo : EC Tableau.inspect permit 0 := by
  emit_ec [@EC.totalOrd]

def emptyEC (m : ℕ) : EC (noWitness (A:=A) m) permit 8 := by emit_ec

def prepEC (d m : ℕ) : EC (Prepared.prep d m) permit 32 := by
  emit_ec [loadEC,@layoutEC]

def levelEC (d m : ℕ) : EC (Prepared.checkLevel d m) permit 0 := by
  emit_ec [inspectTwo,@dataEC,@twoEC,@EC.allTests]

def slotsEC (d : ℕ) (p : Fin m × Fin m) (i : Fin 4) : EC (Rect.slotsF d p i) permit 32 := by
  emit_ec [@fourEC]

def trialEC (hd : 6 ≤ d) (p : Fin m × Fin m) : EC (Rect.trial hd p) permit 64 := by
  emit_ec [testEC,@sampleEC,@slotsEC]

def giveEC (hd : 6 ≤ d) (p : Fin m × Fin m) : EC (Rect.give hd p) permit 8 := by
  emit_ec [searchSix,@sampleEC,@scatterEC,@slotsEC]

end Rank2.OnlineInner
