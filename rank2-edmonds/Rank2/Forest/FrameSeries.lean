import Rank2.Forest.FrameCycle

/-! Independent charges for a sequence of low-rank changes.
The untransformed matrix is a partial sum of individual terms, so
its height grows additively even across singular updates. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Frame.Program
open Code Run

variable {I J T K : Type} [Field K] [DecidableEq K] [DecidableEq I] [DecidableEq J]
    [Fintype I] [Online.Address I] [Online.Address J] [Fintype J] {A : Wire} {x : A K} {g : Gauge K} {h n r : ℕ}
    {M : Matrix I J K} {F : Data I J K}
    {W : Matrix I T K} {U : Matrix T J K}
    {a : Bank A I T} {u : Bank A T J}

def term (W : Matrix I T K) (U : Matrix T J K) (k : T) :=
  W.submatrix id (fun _ : Unit => k) * U.submatrix (fun _ : Unit => k) id

def radius (h r : ℕ) := h+r*(2*h+5)

omit [Online.Address I] [Online.Address J] [DecidableEq K] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem radius_next (hm : Small g (radius h r) M)
    (hw : Small g h W) (hu : Small g h U) (k : T) :
    Small g (radius h (r+1)) (M+term W U k) := by
  intro i j
  rw [Matrix.add_apply,term,mul_unit]
  exact (height_add (hm i j) (height_mul (hw i k) (hu k j))).trans (by
    unfold radius
    rw [Nat.succ_mul r]
    omega)

def series (a : Bank A I T) (u : Bank A T J) :
    List T → Labels I J → Flow (Both A (Live I J)) (fun _ : Labels I J => Live I J)
  | [],L => .send L .snd
  | k::l,L =>
    ((cycle L (fun i _ => a i k) (fun _ => u k)).save .fst).bind (series a u l)

theorem series_ok (l : List T) (hv : Valid M F) (hf : Full F)
    (hm : Small g (radius h r) M) (hh : 2 ≤ h) (hn : r+l.length ≤ n)
    (ha : Delivers g a x W 4 h) (hu : Delivers g u x U 4 h) :
    Arrives g (series a u l F.labels) (x,live M F)
      (Succeeds F.labels (M + (l.map (term W U)).sum) (3*l.length))
      (l.length*cycleW (Fintype.card I) (Fintype.card J))
      (cycleH (Fintype.card I) (Fintype.card J) (radius h n)) := by
  let B := cycleH (Fintype.card I) (Fintype.card J) (radius h n)
  induction l generalizing M F r with
  | nil =>
    simp only [series,List.map_nil,List.sum_nil,add_zero,List.length_nil,mul_zero]
    exact Arrives.send ⟨rfl,Nat.zero_le _,Nat.zero_le _⟩ ⟨F,hv,hf,.refl _ _,rfl,rfl⟩
  | cons k l ih =>
    have hr : radius h r ≤ radius h n := Nat.add_le_add_left
      (Nat.mul_le_mul_right _ ((Nat.le_add_right ..).trans hn)) _
    have hh' : h ≤ radius h n := Nat.le_add_right ..
    have hl := (ha.rows id (fun _ : Unit => k)).weaken le_rfl hh'
    have hr' := (hu.rows (fun _ : Unit => k) id).weaken le_rfl hh'
    have hd := cycled hv hf (hm.mono hr) (hh.trans hh') hl hr'
    have he : Meets ((Code.fst (A := A) (B := Live I J)).run (height g)
        (x,live M F)) x 0 0 := ⟨rfl,le_rfl,le_rfl⟩
    simp only [List.length_cons,List.map_cons,List.sum_cons,← add_assoc,series]
    refine ((hd.save he).bind (v := l.length*cycleW (Fintype.card I) (Fintype.card J))
      (b := B) ?_).weaken (by rw [Nat.succ_mul,Nat.add_comm]) (max_le le_rfl le_rfl)
    rintro _ ⟨_,_⟩ ⟨rfl,G,hg,hG,hc,rfl,rfl⟩
    have hM := radius_next hm ha.small hu.small k
    have ht := ih (r := r+1) hg hG hM (by simp only [List.length_cons] at hn; omega)
    refine ht.change ?_
    rintro _ _ ⟨Q,hq,hQ,hc',rfl,rfl⟩
    exact ⟨Q,hq,hQ,by rw [Nat.mul_succ,Nat.add_comm]; exact hc.trans hc',rfl,rfl⟩

variable [Fintype T] [Online.Address T]

omit [Online.Address I] [Online.Address J] [DecidableEq K] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem terms_eq (W : Matrix I T K) (U : Matrix T J K) :
    ((Online.ordered Finset.univ).map (term W U)).sum = W*U := by
  unfold Online.ordered
  rw [List.Perm.sum_eq (List.Perm.map (term W U)
    (Finset.sort_perm_toList Finset.univ Online.Address.before)),Finset.sum_map_toList]
  ext i j
  simp only [Matrix.sum_apply,term,mul_unit,Matrix.submatrix_apply,id_eq]
  exact Matrix.mul_apply.symm

theorem series_full (hv : Valid M F) (hf : Full F)
    (hm : Small g h M) (hh : 2 ≤ h)
    (ha : Delivers g a x W 4 h) (hu : Delivers g u x U 4 h) :
    Arrives g (series a u (Online.ordered Finset.univ) F.labels) (x,live M F)
      (Succeeds F.labels (M+W*U) (3*Fintype.card T))
      (Fintype.card T*cycleW (Fintype.card I) (Fintype.card J))
      (cycleH (Fintype.card I) (Fintype.card J) (radius h (Fintype.card T))) := by
  have hm' : Small g (radius h 0) M := hm.mono (Nat.le_add_right ..)
  have ht := series_ok (n := Fintype.card T) (Online.ordered Finset.univ) hv hf hm' hh (by simp) ha hu
  rw [terms_eq,Online.length_ordered,Finset.card_univ] at ht
  exact ht

end Rank2.Forest.Frame.Program
