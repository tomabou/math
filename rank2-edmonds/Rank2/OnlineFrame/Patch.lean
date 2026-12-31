import Rank2.OnlineFrame.Vectors
import Rank2.Forest.FirstCode

/-! At most three basis exchanges per pulse. The successive maps obtained
by point updates are discharged when a new vector of labels is read. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192

namespace Rank2.OnlineFrame
open Online Forest Forest.Frame Forest.Frame.Program
variable {I J T : Type} {A B : Wire} {c a b : ℕ}

variable [Fintype I] [Fintype J] [Address I] [Address J] [Listing I] [Listing J]
  [Numbered I] [Numbered J] [Ranked I] [Ranked J] [DecidableEq I]
  {m : Bank A I J} {k : Tail A B I J}

@[macro_inline] def availableEC (h : 1024 ≤ c) (L : Labels I J) (p : I × J) :
    EC (available (A:=A) L p) c 0 := by
  unfold available
  split
  · exact .flag false (by omega)
  exact nz ((Inputs.read EC.snd (by omega)).rows p.1 p.2) (by omega)

@[macro_inline] def repairMoreInternal {n : ℕ}
    (e : ∀ i j, EC (m i j) c a)
    (t : ∀ L, EC (k L) c b)
    (prev : ∀ L, EC (repairCode m k n L) c (b+n*174))
    (hc : 2*a+b+(n+1)*174+256 ≤ c)
    (hi : Listing.fee I ≤ 32) (hj : Listing.fee J ≤ 32)
    (h : 1024 ≤ c) (L : Labels I J) :
    EC (repairCode m k (n+1) L) c (b+(n+1)*174) := by
  rw [repairCode]
  refine sorted (availableEC h L) (fun u => ?_) (by omega)
  cases u with
  | none => exact (t L).mono le_rfl (by omega)

  | some p =>
    let a := exchange (m:=Bank.pull (Code.fst (B:=State I J)) m)
      (fun i j => EC.seq EC.fst (e i j))
      (Inputs.read EC.snd (by omega)) (by omega) hi hj h L p.1 (.inl p.2)
    exact (EC.seq (EC.pair EC.fst a) (prev (Function.update L p.1 (.inl p.2)))).mono
      le_rfl (by omega)

structure RepairMoreInfo (A B : Wire) (I J : Type) where
  m : Bank A I J
  k : Tail A B I J

@[noinline,nospecialize] def repairMoreRun (g : Guard (RepairMoreInfo A B I J)) {n : ℕ}
    (e : ∀ i j, EC (g.spec.m i j) c a)
    (t : ∀ L, EC (g.spec.k L) c b)
    (prev : ∀ L, EC (repairCode g.spec.m g.spec.k n L) c (b+n*174))
    (hc : 2*a+b+(n+1)*174+256 ≤ c)
    (hi : Listing.fee I ≤ 32) (hj : Listing.fee J ≤ 32)
    (h : 1024 ≤ c) (L : Labels I J)
    {K : Type} [Field K] [DecidableEq K] (height : K → ℕ) (data : Storage (Context A I J) K) :=
  (repairMoreInternal e t prev hc hi hj h L).run height data

@[noinline,nospecialize] def repairMorePacked (g : Guard (RepairMoreInfo A B I J)) {n : ℕ}
    (e : ∀ i j, EC (g.spec.m i j) c a)
    (t : ∀ L, EC (g.spec.k L) c b)
    (prev : ∀ L, EC (repairCode g.spec.m g.spec.k n L) c (b+n*174))
    (hc : 2*a+b+(n+1)*174+256 ≤ c)
    (hi : Listing.fee I ≤ 32) (hj : Listing.fee J ≤ 32)
    (h : 1024 ≤ c) (L : Labels I J) :
    EC (repairCode g.spec.m g.spec.k (n+1) L) c (b+(n+1)*174) :=
  { run := fun height data => repairMoreRun g e t prev hc hi hj h L height data
    ok := (repairMoreInternal e t prev hc hi hj h L).ok
    same := (repairMoreInternal e t prev hc hi hj h L).same }

@[macro_inline] def repairMore {n : ℕ}
    (e : ∀ i j, EC (m i j) c a)
    (t : ∀ L, EC (k L) c b)
    (prev : ∀ L, EC (repairCode m k n L) c (b+n*174))
    (hc : 2*a+b+(n+1)*174+256 ≤ c)
    (hi : Listing.fee I ≤ 32) (hj : Listing.fee J ≤ 32)
    (h : 1024 ≤ c) (L : Labels I J) :
    EC (repairCode m k (n+1) L) c (b+(n+1)*174) :=
  Guard.call (P:=fun g : RepairMoreInfo A B I J =>
      (∀ i j, EC (g.m i j) c a) → (∀ L, EC (g.k L) c b) → (∀ L, EC (repairCode g.m g.k n L) c (b+n*174)) → (EC (repairCode g.m g.k (n+1) L) c (b+(n+1)*174)))
    (fun g e t prev => repairMorePacked g e t prev hc hi hj h L)
    (RepairMoreInfo.mk m k) e t prev

@[macro_inline] def replaceInternal
    (e : ∀ i j, EC (m i j) c a)
    (t : ∀ L, EC (k L) c b) (hc : 2*a+b+512 ≤ c)
    (hi : Listing.fee I ≤ 32) (hj : Listing.fee J ≤ 32)
    (h : 1024 ≤ c) (L : Labels I J) (i : I) :
    EC (replaceCode m k L i) c (b+174) := by
  let r : Inputs (Input.read (Code.snd (A:=A) (B:=State I J))) c 0 :=
    Inputs.read EC.snd (by omega)
  unfold replaceCode
  refine sorted (fun j => nz (r.left i j) (by omega)) (fun u => ?_) (by omega)
  cases u with
  | none => exact (t L).mono le_rfl (by omega)
  | some p =>
    let a := exchange (m:=Bank.pull (Code.fst (B:=State I J)) m)
      (fun i j => EC.seq EC.fst (e i j))
      r (by omega) hi hj h L i (.inr p)
    exact (EC.seq (EC.pair EC.fst a) (t (Function.update L i (.inr p)))).mono le_rfl
      (by omega)

structure ReplaceInfo (A B : Wire) (I J : Type) where
  m : Bank A I J
  k : Tail A B I J

@[noinline,nospecialize] def replaceRun (g : Guard (ReplaceInfo A B I J))
    (e : ∀ i j, EC (g.spec.m i j) c a)
    (t : ∀ L, EC (g.spec.k L) c b) (hc : 2*a+b+512 ≤ c)
    (hi : Listing.fee I ≤ 32) (hj : Listing.fee J ≤ 32)
    (h : 1024 ≤ c) (L : Labels I J) (i : I)
    {K : Type} [Field K] [DecidableEq K] (height : K → ℕ) (data : Storage (Context A I J) K) :=
  (replaceInternal e t hc hi hj h L i).run height data

@[noinline,nospecialize] def replacePacked (g : Guard (ReplaceInfo A B I J))
    (e : ∀ i j, EC (g.spec.m i j) c a)
    (t : ∀ L, EC (g.spec.k L) c b) (hc : 2*a+b+512 ≤ c)
    (hi : Listing.fee I ≤ 32) (hj : Listing.fee J ≤ 32)
    (h : 1024 ≤ c) (L : Labels I J) (i : I) :
    EC (replaceCode g.spec.m g.spec.k L i) c (b+174) :=
  { run := fun height data => replaceRun g e t hc hi hj h L i height data
    ok := (replaceInternal e t hc hi hj h L i).ok
    same := (replaceInternal e t hc hi hj h L i).same }

@[macro_inline] def replace
    (e : ∀ i j, EC (m i j) c a)
    (t : ∀ L, EC (k L) c b) (hc : 2*a+b+512 ≤ c)
    (hi : Listing.fee I ≤ 32) (hj : Listing.fee J ≤ 32)
    (h : 1024 ≤ c) (L : Labels I J) (i : I) :
    EC (replaceCode m k L i) c (b+174) :=
  Guard.call (P:=fun g : ReplaceInfo A B I J =>
      (∀ i j, EC (g.m i j) c a) → (∀ L, EC (g.k L) c b) → (EC (replaceCode g.m g.k L i) c (b+174)))
    (fun g e t => replacePacked g e t hc hi hj h L i)
    (ReplaceInfo.mk m k) e t

end Rank2.OnlineFrame
