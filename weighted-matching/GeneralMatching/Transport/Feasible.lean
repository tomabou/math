import GeneralMatching.Transport.Optimal
import GeneralMatching.Transport.Loop
import BinaryNear.Process

/-! 供給と容量の証明、費用を変更するたびに使う分数証明書の構成。 -/
namespace GM.Trans
open WM WM.Root WM.BinaryNear
open WM.Flow (Changes)
open FlowLP (Balanced cost grad Optimal)
open Finset
noncomputable section

def rhs (U : ℕ) (d : Changes) (z : ℕ → ℝ) := (U:ℝ) * Flow.effect z d
abbrev Bal (U : ℕ) (d : Changes) (l : ListE) :=
  Balanced front back l.toFinset (rhs U d)

structure Possible (U : ℕ) (d : Changes) (l : ListE) : Prop where
  exists_bal : ∃ x, Bal U d l x
  cap : ∀ x, Bal U d l x → ∀ i ∈ l, x i ≤ U

structure Data (L q U : ℕ) (d : Changes) (l : ListE) : Prop where
  numbered : (l.map number).Nodup
  limits : ∀ e ∈ l, src e < q ∧ dst e < q
  simple : (l.map (address q)).Nodup
  size : l.length+(q+q) ≤ 2^L
  pos : 0 < U
  unit : U ≤ (2^L)^2
  legal : Flow.legal (Chain.n L) d
  lengthD : d.length ≤ 2^L
  feasible : Possible U d l

variable {U L q : ℕ} {d : Changes} {l m : ListE} {e : Item} {x : Item → ℕ}

def lift0 (m : ListE) (x : Item → ℕ) (i : Item) := if i ∈ m then x i else 0

theorem lift_cost (sub : m ⊆ l) (x : Item → ℕ) (c : Item → ℝ) :
    cost l.toFinset (lift0 m x) c = cost m.toFinset x c := by
  have ht : m.toFinset ⊆ l.toFinset := fun _ hi => List.mem_toFinset.mpr (sub (List.mem_toFinset.mp hi))
  calc
    _ = cost m.toFinset (lift0 m x) c := by
      exact (sum_subset ht (fun i _ hi => by simp [lift0,List.mem_toFinset.not.mp hi])).symm
    _ = _ := sum_congr rfl (fun i hi => by simp [lift0,List.mem_toFinset.mp hi])

theorem lift_bal (sub : m ⊆ l) (h : Bal U d m x) : Bal U d l (lift0 m x) :=
  fun z => (lift_cost sub x _).trans (h z)

theorem restrict_bal (sub : m ⊆ l) (h : Bal U d l x) (keep : ∀ e ∈ l, x e ≠ 0 → e ∈ m) :
    Bal U d m x := by
  intro z
  rw [← h z]
  apply sum_subset (fun _ hi => List.mem_toFinset.mpr (sub (List.mem_toFinset.mp hi)))
  intro i hi hn
  have hz : x i = 0 := by_contra fun ne => hn (List.mem_toFinset.mpr (keep i (List.mem_toFinset.mp hi) ne))
  simp [hz]

theorem Possible.sub (h : Possible U d l) (hs : m ⊆ l) (hm : ∃ y, Bal U d m y) :
    Possible U d m := by
  refine ⟨hm,fun y hy i hi => ?_⟩
  simpa [lift0,hi] using h.cap _ (lift_bal hs hy) i (hs hi)

def Data.graph (h : Data L q U d l) : Net := ⟨q,q,l,h.numbered,h.limits⟩

theorem Data.length (h : Data L q U d l) : l.length ≤ 2^L := (Nat.le_add_right ..).trans h.size

theorem Data.inside (h : Data L q U d l) : Inside (L+1) l := by
  intro i hi
  have := h.limits i hi
  have := h.size
  unfold front back Direct.left Direct.right
  rw [pow_succ]
  omega

theorem Data.key (h : Data L q U d l) (he : e ∈ l) : address q e < 2^(2*L) := by
  obtain ⟨hu,hv⟩ := h.limits e he
  have small : q ≤ 2^L := by have := h.size; omega
  calc
    _ < (src e+1)*q := by rw [Nat.succ_mul]; exact Nat.add_lt_add_left hv _
    _ ≤ 2^L*2^L := Nat.mul_le_mul (hu.trans_le small) small
    _ = _ := by rw [two_mul L,pow_add]

theorem Data.sub (h : Data L q U d l) (hs : m.Sublist l) (hm : ∃ y, Bal U d m y) :
    Data L q U d m :=
  ⟨h.numbered.sublist (hs.map _), fun i hi => h.limits i (hs.subset hi),
    h.simple.sublist (hs.map _),(Nat.add_le_add_right hs.length_le _).trans h.size,
    h.pos,h.unit,h.legal,h.lengthD,h.feasible.sub hs.subset hm⟩

theorem Data.perm (h : Data L q U d l) (hp : l.Perm m) : Data L q U d m := by
  have ok : Possible U d m := by
    have heq : l.toFinset = m.toFinset := by ext; simp only [List.mem_toFinset,hp.mem_iff]
    apply h.feasible.sub hp.symm.subset
    unfold Bal
    rw [← heq]
    exact h.feasible.exists_bal
  exact ⟨(hp.map _).nodup_iff.mp h.numbered,fun i hi => h.limits i (hp.symm.subset hi),
    (hp.map _).nodup_iff.mp h.simple,by rw [← hp.length_eq]; exact h.size,
    h.pos,h.unit,h.legal,h.lengthD,ok⟩

def normalized (U : ℕ) (x : Item → ℕ) (i : Item) := (x i:ℝ) / U

theorem Data.price (h : Data L q U d l) (opt : Optimal front back l.toFinset (rhs U d) wt x) :
    ∃ p, Fractional.Certificate (sys h.graph d) ((2^L:ℕ):ℝ) (normalized U x) p := by
  obtain ⟨p,hp⟩ := opt.price
  have up : (0:ℝ) < U := by exact_mod_cast h.pos
  refine ⟨Direct.split p,?_,?_,?_,?_,?_⟩
  · intro i hi
    refine ⟨div_nonneg (by positivity) up.le, (div_le_one up).mpr ?_⟩
    exact_mod_cast h.feasible.cap x opt.bal i (List.mem_toFinset.mp hi)
  · intro i _ hn
    have ne : x i ≠ 0 := fun hz => hn (by simp [normalized,hz])
    have one : 1 ≤ (x i:ℝ) := by exact_mod_cast Nat.one_le_of_lt (Nat.pos_of_ne_zero ne)
    have cap : (U:ℝ) ≤ ((2^L:ℕ):ℝ)^2 := by exact_mod_cast h.unit
    unfold normalized
    rw [← mul_div_assoc,le_div_iff₀ up,one_mul]
    exact cap.trans (le_mul_of_one_le_right (sq_nonneg _) one)
  · intro z
    have eq := opt.bal (Direct.merge z)
    have edge (i : Item) : grad front back (Direct.merge z) i = (sys h.graph d).B z i := by
      change (Direct.split (Direct.merge z)).1 (src i) -
        (Direct.split (Direct.merge z)).2 (dst i) = _
      rw [Direct.split_merge]
      rfl
    rw [funext edge] at eq
    change (∑ i ∈ l.toFinset, ((x i:ℝ)/U) * (sys h.graph d).B z i) = Flow.effect (Direct.merge z) d
    simp only [div_mul_eq_mul_div]
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    rw [← div_eq_mul_inv]
    exact (div_eq_iff up.ne').mpr (eq.trans (mul_comm ..))
  · intro i hi
    exact sub_nonneg.mpr (hp.le i hi)
  · intro i hi hn
    exact sub_eq_zero.mpr (hp.eq i hi (fun hz => hn (by simp [normalized,hz]))).symm

theorem Data.opt (h : Data L q U d l) : ∃ x, Optimal front back l.toFinset (rhs U d) wt x := by
  obtain ⟨x,p,hx,hd⟩ := FlowLP.choose_bounded h.feasible.exists_bal
    (fun y hy i hi => h.feasible.cap y hy i (List.mem_toFinset.mp hi)) wt
  exact ⟨x,hd.optimal hx⟩

theorem Data.cut {t : Near.Plan} (good : Near.Good t L) (h : Data L q U d l)
    (opt : Optimal front back l.toFinset (rhs U d) wt x) :
    let m := reduce t (L,q,d,l)
    m.Sublist l ∧ (∀ i ∈ l, x i ≠ 0 → i ∈ m) ∧
    (∃ p, ∀ i ∈ m, gap p i = wt i) ∧ (P.reduce t).time (L,q,d,l) ≤ Near.cost t L+Near.setupFee t L := by
  obtain ⟨p,hp⟩ := h.price opt
  obtain ⟨r,ht⟩ := reduce_spec (G:=h.graph) good h.size h.simple hp h.legal h.lengthD
  obtain ⟨z,hz⟩ := r.flat
  refine ⟨r.sub,?_,⟨Direct.merge z,?_⟩,ht⟩
  · intro i hi ne
    exact List.mem_toFinset.mp (r.keep i (List.mem_toFinset.mpr hi)
      (div_ne_zero (by exact_mod_cast ne) (by exact_mod_cast h.pos.ne')))
  · intro i hi
    change (Direct.split (Direct.merge z)).1 (src i) - (Direct.split (Direct.merge z)).2 (dst i) = wt i
    rw [Direct.split_merge]
    exact (sub_eq_zero.mp (hz i hi)).symm

end
end GM.Trans
