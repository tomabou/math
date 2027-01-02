import NR15.Tier.TkVault
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Chamber.Vault
open NR53 Front Phys Classical
variable {F : Type} [Field F] {i j k n m h q l p t r a b : ℕ}
    {u v w : Pile F} {z : Agenda F} {count date : ℕ → ℕ}
    {sp : Spine F}
variable {c y : Store F} {s s' : Sheet} {f : Piece F} {x : Library F}

def reset (F : Type) [Field F] : Store F :=
  ((0,0,0),fun _ => (0,(0,0),(0,0,0,0,0,0),(0,0,0),(0,0,0,0,0),0,false,0,0))

def append (c : Store F) (l h : ℕ) (f : Piece F) : Store F :=
  ((l,h,segments c+1),store (key c) (segments c) (ht c,f))

def change (c : Store F) (l h : ℕ) : Store F :=
  ((l,h,if h < ht c then Strips.reduced (segments c) (ht c) (key c) else segments c),key c)

def put (c : Store F) (l h : ℕ) (f : Piece F) : Store F :=
  if ht c < h then append c l h f else change c l h

theorem empty (h : u.2.1 = 0) (l : u.1 = 0) : Valid n q s (reset F) u :=
  ⟨Nat.zero_le _,l.symm,h.symm,Strips.empty _ _⟩

theorem Agrees.later (a : Agrees n q s s') {y : Sheet}
    (l : q ≤ h) (b : Agrees n h s' y) : Agrees n q s y :=
  fun i e j r => (b i (e.trans_le l) j r).trans (a i e j r)

theorem append_valid (r : Valid n q s c u) (l : Agrees n q s s')
    (z₁ : u.2.1 < v.2.1) (z₂ : ∀ i < u.2.1, item v i = item u i)
    (z₃ : ∀ i, u.2.1 ≤ i → i < v.2.1 → Fits n (q+1) s' v i f) :
    Valid n (q+1) s' (append c v.1 v.2.1 f) v := by
  refine ⟨Nat.succ_le_succ r.cap,rfl,rfl,?_⟩
  apply r.sorted.snoc (a:=f) (r.depth.trans_lt z₁)
  · exact store_same _ _ _
  · exact fun i p => ite_eq_right p.ne
  · intro i a g b w e
    exact (b _ (l.later (Nat.le_succ q) e)).trans (z₂ i (a.trans_eq r.depth)).symm
  exact fun i a b => z₃ i (r.depth.symm.trans_le a) b

theorem change_valid (r : Valid n q s c u) (l : Agrees n q s s')
    (z₁ : v.2.1 = u.2.1 ∨ v.2.1+1 = u.2.1) (z₂ : ∀ i < v.2.1, item v i = item u i) :
    Valid n (q+1) s' (change c v.1 v.2.1) v := by
  have e : Strips.Good (segments (change c v.1 v.2.1)) v.2.1 (key c) (Fits n q s u) := by
    change Strips.Good (if v.2.1 < ht c then _ else segments c) _ _ _
    rcases z₁ with z|z
    · rw [ite_eq_right (by rw [z,r.depth];exact lt_irrefl _),z,← r.depth]
      exact r.sorted
    have w : v.2.1+1 = ht c := z.trans r.depth.symm
    rw [ite_eq_left (by omega),show v.2.1 = ht c - 1 by omega]
    exact r.sorted.reduced (by omega)
  refine ⟨?_,rfl,rfl,e.congr (fun _ _ => rfl) (fun i b _ p w a =>
    (p _ (l.later (Nat.le_succ q) a)).trans (z₂ _ b).symm)⟩
  have := r.cap
  change (if v.2.1 < ht c then Strips.reduced _ _ _ else segments c) ≤ _
  unfold Strips.reduced;split_ifs <;> omega

end NR15.Chamber.Vault
