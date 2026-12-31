import Rank2.OnlineMatrix.Names

/-! Allocate a table from a vector in key order, without computing the
inverse permutation. At each internal node only the split key is used. -/
set_option autoImplicit false
namespace Rank2.Online.Ordinal.Names
open Address
variable {I A : Type} [Address I] (u : Names I) {N w : ℕ}

@[instance_reducible] def keys : Address (Fin u.n) where
  span := span I
  key i := key (u.atPos i)
  lt i := Address.lt (u.atPos i)
  inj := fun _ _ e => u.inj (Address.inj e)

def positions := Listing.finUp u.n u.n le_rfl

theorem positions_ok :
    u.positions.val.length = u.n ∧ (@Sorted _ u.keys u.positions.val) ∧
    (∀ i, i ∈ u.positions.val) ∧ u.positions.work ≤ 16*u.n+8 := by
  obtain ⟨hl,hm,hs,hw,-⟩ := Listing.finUp_ok u.n u.n le_rfl
  refine ⟨hl,?_,fun i => (hm i).mpr (by omega),hw⟩
  exact List.Pairwise.imp (fun {i j} e => u.lt i j e) hs

def alloc (f : Fin u.n → Run A) :=
  @Store.build _ _ u.keys u.positions.val u.positions_ok.2.1 u.positions_ok.2.2.1 f

def scatter (f : Fin u.n → Run A) : Run (Store I A) :=
  let t := u.alloc f
  have hf : ∀ i : I, (t.val.tree.read (key i)).val.isSome := by
    intro i
    obtain ⟨j,rfl⟩ := u.all i
    exact t.val.full j
  ⟨⟨key,Address.inj,t.val.tree,hf⟩,t.work + u.positions.work + 24,t.peak⟩

theorem scatter_at (f : Fin u.n → Run A) (i : Fin u.n) :
    ((u.scatter f).val.read (u.atPos i)).val = (f i).val :=
  @Store.read_build _ _ u.keys _ u.positions_ok.2.1 u.positions_ok.2.2.1 f i

theorem scatter_inv (f : Fin u.n → Run A) (i : I) :
    ((u.scatter f).val.read i).val = (f (u.eqv.symm i)).val := by
  have h := u.scatter_at f (u.eqv.symm i)
  change ((u.scatter f).val.read (u.eqv (u.eqv.symm i))).val = _ at h
  rwa [Equiv.apply_symm_apply] at h

theorem scatter_depth (f : Fin u.n → Run A) :
    (u.scatter f).val.tree.depth ≤ limit u.n :=
  (@Store.depth_build _ _ u.keys _ u.positions_ok.2.1 u.positions_ok.2.2.1 f).trans
    (limit_mono u.positions_ok.1.le)

theorem scatter_peak (f : Fin u.n → Run A) (hf : ∀ i, (f i).peak = 0) :
    (u.scatter f).peak = 0 := by
  change (u.alloc f).peak = 0
  rw [show (u.alloc f).peak = _ from @Store.peak_build _ _ u.keys _ u.positions_ok.2.1 u.positions_ok.2.2.1 f]
  exact Nat.eq_zero_of_le_zero (leafPeak_le.mpr (fun i _ => (hf i).le))

omit [Address I] in
theorem cost_le {T : Type} (l : List T) (f : T → Run A) (h : ∀ i, (f i).work ≤ w) :
    leafWork f l ≤ l.length*w := by
  induction l with
  | nil => simp [leafWork]
  | cons a l ih =>
    change (f a).work + leafWork f l ≤ _
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm _ w]
    exact Nat.add_le_add (h a) ih

theorem scatter_work (f : Fin u.n → Run A) (hn : u.n ≤ N) (hf : ∀ i, (f i).work ≤ w) :
    (u.scatter f).work ≤ u.n*w+(1+u.n)*rate N := by
  have h := @Store.work_build _ _ u.keys _ u.positions_ok.2.1 u.positions_ok.2.2.1 f
  have g := cost_le u.positions.val f hf
  change (u.alloc f).work ≤ leafWork f u.positions.val + 256 * limit u.positions.val.length * u.positions.val.length + 24 at h
  rw [u.positions_ok.1] at h g
  have ht := u.positions_ok.2.2.2
  have hk := limit_mono hn
  have hh := Nat.mul_le_mul_right u.n hk
  have hm := Nat.mul_le_mul_right u.n (show 1 ≤ limit N by unfold limit;omega)
  change (u.alloc f).work + u.positions.work + 24 ≤ _
  rw [Nat.add_mul 1 u.n,Nat.one_mul,rate,Nat.mul_left_comm u.n 8192, Nat.mul_comm u.n (limit N)]
  rw [Nat.mul_assoc 256] at h
  rw [Nat.one_mul] at hm
  have := rate_large N
  unfold rate at this
  omega

end Rank2.Online.Ordinal.Names

