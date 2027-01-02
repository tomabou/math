import NR15.Tier.EdLoad
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Book.Double
open Finset Substitute Substitute.Pool NR53.Recovery.Labels Mid Force
variable {F W : Type} [Field F] [DecidableEq F] {J K : Type*} {s : ℝ}
  {a : Argument F} {z : Region} {u : ℕ}

open Matrix Skew Wedge Wedge.Recover
variable {n : ℕ} {j k : Fin n} {π σ : Fin n → ℤ}
  {L : Set (Fin n)} {Q : Tagged F (Fin n) (Fin n)}

def hit (a : Argument F) : ℕ :=
  largest (fun i => !decide (a.2 i = 0)) (fun _ => 0) (count a)

def tip (a : Argument F) : Return F :=
  (0,store (fun _ => 0) (hit a) (1 / a.2 (hit a)),
     store (store noneChosen (hit a) true) a.1.2.1.2.1 true)

theorem paid_tip (a : J → Argument F) :
    Paid F a (fun i => tip (a i)) (fun i => (count (a i):ℝ)+1) := by
  have b : Budget (fun i => (count (a i):ℝ)+1) :=
    fun i => le_add_of_nonneg_left (Nat.cast_nonneg _)
  have x := Fixed.var (F:=F) (X:=Argument F)
  have y := Fixed.var (F:=F) (X:=Argument F × ℕ)
  have e := x.fst.fst.snd.argmax (y.fst.snd.get y.snd).isZero.neg (.int 0)
    a b (fun i => le_add_of_nonneg_right zero_le_one)
  have v := (Fixed.lit 0).empty.put y.snd ((Fixed.lit 1).div (y.fst.snd.get y.snd))
  have m := ((Fixed.bit false).empty.put y.snd (.bit true)).put y.fst.fst.snd.fst.snd.fst (.bit true)
  exact (Paid.input.pair e).thenFixed ((Fixed.lit 0).pair (v.pair m)) b

theorem hit_lt (d : count a = n) (e : atN n a.2 ≠ 0) :
    ∃ k : Fin n, hit a = k.val ∧ atN n a.2 k ≠ 0 := by
  obtain ⟨i,h⟩ := Function.ne_iff.mp e
  let g := fun i => !decide (a.2 i = 0)
  have y : g i.val = true := by simpa [g] using (show a.2 i.val ≠ 0 from h)
  have t := (largest_spec g (fun _ => 0) (count a) _ (d.symm ▸ i.isLt) y).1
  have q := largest_bound g (fun _ => 0) (count a)
  have m : hit a < n := by
    change hit a < count a ∨ hit a = 0 at q
    have hn := i.isLt
    omega
  exact ⟨⟨_,m⟩,rfl,by simpa [g,atN,hit] using t⟩

theorem tip_pair (d : hit a = k.val) (e : a.1.2.1.2.1 = j.val) :
    Pool.chosen n (tip a).2.2 = {j,k} ∧
      atN n (tip a).2.1 = ((atN n a.2 k)⁻¹ • Skew.axis F k) := by
  simp only [tip,d,e,one_div]
  constructor
  · ext i
    by_cases b : i = j
    · simp [b]
    rw [chosen_iff,store_other _ _ (show i.val ≠ j.val from fun h => b (Fin.ext h)),
      ← chosen_iff]
    rw [show Pool.chosen n (store noneChosen k.val true) = {k} from chosen_single _]
    simp [b]
  funext i
  by_cases r : i = k
  · subst i; simp [atN,Skew.axis]
  · simp [atN,store,Skew.axis,r,show i.val ≠ k.val from fun e => r (Fin.ext e)]

def Starred (Q : Tagged F (Fin n) (Fin n)) (j : Fin n) (L : Set (Fin n)) :=
  ∀ k ∈ L, k ≠ j → Has (Q {j,k}) j 0 (Skew.axis F k)

theorem terminal_shot (d : count a = n) (e : a.1.2.1.2.1 = j.val)
    (r : Starred Q j L) {p s : ℤ} (q : Query π σ j L p s (atN n a.2)) :
    Shot (Q (Pool.chosen n (tip a).2.2)) j (atN n a.2) (tip a).1 (atN n (tip a).2.1) := by
  obtain ⟨k,h,t⟩ := hit_lt d q.nonzero
  obtain ⟨l,f,_⟩ := q.supported k t
  obtain ⟨b,c⟩ := tip_pair h e
  rw [b,c]
  exact (r k l f).at_tip f t

end NR53.Recovery.Book.Double

