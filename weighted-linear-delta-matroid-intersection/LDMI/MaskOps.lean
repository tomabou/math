import LDMI.Bits

/-! Set operations use bit-by-bit tabulation. Images and unions
over a family use a second scan, with no injectivity assumption. -/
open Finset
open scoped symmDiff
namespace LDMI.Prog
variable {K W Γ A V I : Type} [Field K] [DecidableEq K] [Field W] [LinearOrder W]
  {m : Scale K W} {a b d i j k : ℕ} [DecidableEq V]
  {S T : Γ → Finset V} {u : Γ → V}

def union (p : Prog m a i S) (v : Range m V) (q : Prog m b j T) :
    Prog m (max (max a b) 1) (i+j+100) (fun x => S x ∪ T x) := by
  let e := arg m ((Finset V × Finset V) × V)
  let z := (e.snd.mem v e.fst.fst).or (e.snd.mem v e.fst.snd)
  exact ((p.pair q).seq (z.mask v (S := fun y => y.1 ∪ y.2)
    (fun _ _ => mem_union.symm))).fit _ _ (by omega) (by omega)
def inter (p : Prog m a i S) (v : Range m V) (q : Prog m b j T) :
    Prog m (max (max a b) 1) (i+j+100) (fun x => S x ∩ T x) := by
  let e := arg m ((Finset V × Finset V) × V)
  let z := (e.snd.mem v e.fst.fst).and (e.snd.mem v e.fst.snd)
  exact ((p.pair q).seq (z.mask v (S := fun y => y.1 ∩ y.2)
    (fun _ _ => mem_inter.symm))).fit _ _ (by omega) (by omega)
def diff (p : Prog m a i S) (v : Range m V) (q : Prog m b j T) :
    Prog m (max (max a b) 1) (i+j+100) (fun x => S x \ T x) := by
  let e := arg m ((Finset V × Finset V) × V)
  let z := (e.snd.mem v e.fst.fst).and (e.snd.mem v e.fst.snd).neg
  exact ((p.pair q).seq (z.mask v (S := fun y => y.1 \ y.2)
    (fun _ _ => mem_sdiff.symm))).fit _ _ (by omega) (by omega)
def symm (p : Prog m a i S) (v : Range m V) (q : Prog m b j T) :
    Prog m (max (max a b) 1) (i+j+220) (fun x => S x ∆ T x) := by
  let e := arg m ((Finset V × Finset V) × V)
  let l := e.snd.mem v e.fst.fst
  let r := e.snd.mem v e.fst.snd
  let z := (l.and r.neg).or (r.and l.neg)
  exact ((p.pair q).seq (z.mask v (S := fun y => y.1 ∆ y.2)
    (fun _ _ => mem_symmDiff.symm))).fit _ _ (by omega) (by omega)
def insert (p : Prog m a i S) (v : Range m V) (q : Prog m b j u) :
    Prog m (max (max a b) 1) (i+j+160) (fun x => Insert.insert (u x) (S x)) :=
  (((q.single v).union v p).fit _ _ (by omega) (by omega)).congr (fun _ => singleton_union ..)
def erase (p : Prog m a i S) (v : Range m V) (q : Prog m b j u) :
    Prog m (max (max a b) 1) (i+j+160) (fun x => (S x).erase (u x)) :=
  ((p.diff v (q.single v)).fit _ _ (by omega) (by omega)).congr (fun _ => by ext; grind)

def image [DecidableEq I] {f : Γ → V → I} (p : Prog m a i S)
    (v : Range m V) (w : Range m I) (q : Prog m b j f) :
    Prog m (max (max a b) 2) (i+j+250) (fun x => (S x).image (f x)) := by
  let e := arg m (((Finset V × (V → I)) × I) × V)
  let z := ((e.snd.mem v e.fst.fst.fst).and
    ((e.fst.fst.snd.get v e.snd).eqI w e.fst.snd)).any v
  exact ((p.pair q).seq (z.mask w (S := fun y => y.1.image y.2)
    (fun _ _ => by simp only [mem_image]))).fit _ _ (by omega) (by omega)

def biUnion [DecidableEq I] {f : Γ → V → Finset I} (p : Prog m a i S)
    (v : Range m V) (w : Range m I) (q : Prog m b j f) :
    Prog m (max (max a b) 2) (i+j+250) (fun x => (S x).biUnion (f x)) := by
  let e := arg m (((Finset V × (V → Finset I)) × I) × V)
  let z := ((e.snd.mem v e.fst.fst.fst).and
    (e.fst.snd.mem w (e.fst.fst.snd.get v e.snd))).any v
  exact ((p.pair q).seq (z.mask w (S := fun y => y.1.biUnion y.2)
    (fun _ _ => by simp only [mem_biUnion]))).fit _ _ (by omega) (by omega)

def update {f : Γ → V → A} {g : Γ → A} (p : Prog m a i f)
    (v : Range m V) (q : Prog m b j u) (r : Prog m d k g) :
    Prog m (max (max a (max b d)) 1) (i+j+k+160)
      (fun x => Function.update (f x) (u x) (g x)) := by
  let e := arg m (((V → A) × V × A) × V)
  let z := (e.snd.eqI v e.fst.snd.fst).ite e.fst.snd.snd (e.fst.fst.get v e.snd)
  refine (((p.pair (q.pair r)).seq (z.tab v)).fit _ _ (by omega) (by omega)).congr (fun x => ?_)
  funext l
  by_cases h : l = u x
  · subst l; simp
  simp [h]

end LDMI.Prog
