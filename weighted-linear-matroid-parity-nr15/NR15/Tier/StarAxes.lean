import NR15.Tier.ChunkCost
import NR15.Tier.SelectorCost

/-!
The coordinates for the inner rank profile are the black rows and
the legs of common candidate pairs. Repeated entries in this list
cost time but are harmless. Both kinds of exterior coordinates are
addressed by their original numbers.
-/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Builder
open NR53 NR15.Tier.Stream Sparse Trim Matrix Sum Ordinary
open scoped Classical
variable {F W : Type} [Field F] {x : Input F} {a : Mem ℕ}
  {leg : Y x → B x ⊕ W} {z : B x ⊕ W → ℕ}
  {K : Matrix (B x) W F} {f : B x ⊕ W → F}

structure Stars (x : Input F) (leg : Y x → B x ⊕ W) : Prop where
  separate : ∀ j k, leg (j,true) ≠ leg (k,false)
  branch : ∀ j k, leg (j,true) = leg (k,true) → leg (j,false) = leg (k,false)

def axisNo (x : Input F) (a : Mem ℕ) (j : ℕ) :=
  if slot x j < black x then slot x j + 1 else a j+1

def placeNo (z : B x ⊕ W → ℕ) (k : B x ⊕ W) := z k+1

def centerAt (x : Input F) (a : Mem ℕ) (w : Index) (r : ℕ) :=
  if r < black x then r+1 else
    let l := w.2.1 ((r-black x)/2)
    if l < black x then 1 else axisNo x a (2*(l-black x)+(r-black x)%2)

def center (x : Input F) (a : Mem ℕ) (w : Index) : Ids :=
  (black x + 2*w.1,tab 0 (black x + 2*w.1) (centerAt x a w))

def markedAxes (c : Ids) :=
  NR53.scan (fun _ => false) (fun i v => store v (c.2 i) true) c.1

theorem markedAxes_iff (c : Ids) (k : ℕ) : markedAxes c k = true ↔ Center c k := by
  rcases c with ⟨m,c⟩
  induction m with
  | zero => simp [markedAxes,NR53.scan,Center]
  | succ m ih =>
    change store (markedAxes (m,c)) (c m) true k = true ↔ _
    by_cases e : c m = k
    · exact iff_of_true (by simp [e]) ⟨m,Nat.lt_succ_self _,e⟩
    rw [store_other _ _ (Ne.symm e),ih]
    constructor
    · rintro ⟨j,r,t⟩
      exact ⟨j,Nat.lt_succ_of_lt r,t⟩
    · rintro ⟨j,r,t⟩
      change j < m+1 at r
      have v : j ≠ m := fun q => e (q ▸ t)
      exact ⟨j,by dsimp; omega,t⟩

variable (p : Represents x K f leg (locY x)) (t : Numbers x leg z a)

include p t in
omit [Field F] in
theorem axisNo_eq (j : Y x) : axisNo x a (locY x j) = placeNo z (leg j) := by
  cases e : leg j with
  | inl i =>
    simp only [axisNo,p.blackSlot _ _ e,ite_eq_left i.isLt,placeNo,t.black]
  | inr w =>
    rw [axisNo,ite_eq_right (not_lt.mpr (p.whiteSlot _ _ e)),t.white _ _ e]
    rfl

include t in
omit [Field F] in
theorem center_black (w : Index) (i : B x) : Center (center x a w) (placeNo z (inl i)) := by
  have l : i.val < black x + 2*w.1 := i.isLt.trans_le (Nat.le_add_right _ _)
  exact ⟨i.val,l,by simp [center,tab_in _ _ l,centerAt,i.isLt,placeNo,t.black]⟩

variable {w : Index} {u : Mem Bool} (index : Indexed u (even x).pairs w)

include p t index in
theorem center_candidate (j : Fin (count x)) (b : Bool)
    (r : u (candidatePair x j).val = true) :
    Center (center x a w) (placeNo z (leg (j,b))) := by
  obtain ⟨v,e⟩ := index.upper _ (candidatePair x j).isLt r
  let i := w.2.2 (candidatePair x j).val
  have q : i < w.1 := v
  have bnd : b.toNat < 2 := by cases b <;> decide
  let k := black x + 2*i + b.toNat
  have lk : k < black x + 2*w.1 := by unfold k; omega
  have a₀ : (k-black x)/2 = i := by unfold k; omega
  have b₀ : (k-black x)%2 = b.toNat := by unfold k; omega
  refine ⟨k,lk,?_⟩
  rw [center]
  dsimp only
  rw [tab_in _ _ lk,centerAt,ite_eq_right (show ¬k < black x by unfold k; omega)]
  change w.2.1 (w.2.2 (black x+j.val)) = black x+j.val at e
  simp only [a₀,b₀,i,e,candidatePair,not_lt.mpr (Nat.le_add_right _ _),ite_false,
    Nat.add_sub_cancel_left]
  exact axisNo_eq p t (j,b)

include p t index in
theorem center_real (pos : 0 < black x) (r : Fin (center x a w).1) :
    ∃ k, placeNo z k = (center x a w).2 r.val := by
  have e : (center x a w).2 r.val = centerAt x a w r.val :=
    tab_in _ _ r.isLt
  rw [e,centerAt]
  split
  next l => exact ⟨inl ⟨r.val,l⟩,by simp [placeNo,t.black]⟩
  next l =>
    let i := (r.val-black x)/2
    have v : i < w.1 := by
      have c : r.val < black x + 2*w.1 := r.isLt
      unfold i
      omega
    let j : P x := ⟨w.2.1 i,(index.lower _ v).1⟩
    change ∃ k, placeNo z k = if j.val < black x then 1 else
      axisNo x a (2*(j.val-black x)+(r.val-black x)%2)
    split
    · exact ⟨inl ⟨0,pos⟩,by simp [placeNo,t.black]⟩
    next g =>
      have m : j.val < black x + count x := j.isLt
      let b := decide ((r.val-black x)%2 = 1)
      have d : b.toNat = (r.val-black x)%2 := by
        by_cases e : (r.val-black x)%2 = 1
        · simp [b,e]
        · simp [b,show (r.val-black x)%2 = 0 by omega]
      let y : Y x := (⟨j.val-black x,by omega⟩,b)
      refine ⟨leg y,?_⟩
      rw [← d]
      exact (axisNo_eq p t y).symm

end NR15.Tier.Builder
