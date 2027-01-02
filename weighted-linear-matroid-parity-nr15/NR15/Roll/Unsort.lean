import NR15.Roll.Sweep
import NR15.Roll.Stroke
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Scale
open NR15.Spur
open NR53 NR53.Repair Matrix Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l b t r a d u v N H M Q W : ℕ}
  {i j : Fin n} {Y : Type} {κ : Replace.Packet F} {m : Mem Bool} {μ : Fin n → Prop}
  {ι : Type*} {S U : ι → ℝ} {δ : ℝ} {α : ι → Y}
  {f : ι → Replace.Packet F} {g : ι → Mem Bool} {y : ι → Schedule}
  {n₀ d₀ a₀ b₀ h₀ M₀ N₀ Q₀ k₀ q₀ t₀ : ι → ℕ} {m₀ : ι → Bool}
  {w : ι → Mem ℤ} {X : ι → Grid F} {s : ι → Ids}



theorem RoutePermit.wide_right (p : RoutePermit n d N H M Q κ m)
    (c : b ≤ n) (t : b ≤ H*H) :
    WidePrepared n n b N H M Q κ (plan n κ m) := by
  obtain ⟨i,μ,y⟩ := p
  obtain ⟨W,e,h⟩ := y.score
  letI : NeZero n := i
  exact ⟨i,d,μ,m,W,y.enough,e,h,h.labels,⟨Or.inl rfl,c,le_rfl,(min_le_left ..).trans t⟩,
    fun q t a => ⟨(y.white q t a).positive,(y.white q t a).lower,(y.white q t a).length⟩⟩

theorem paid_unsorted (d : 0 < δ)
    (h : ∀ i, RoutePermit (n₀ i) (d₀ i) (N₀ i) (h₀ i) (M₀ i) (Q₀ i) (f i) (g i))
    (c : ∀ i, b₀ i ≤ n₀ i) (t : ∀ i, b₀ i ≤ h₀ i*h₀ i)
    (e : ι → Bool) (U : ι → Grid F) :
    Paid F (fun i => ((((n₀ i,b₀ i),h₀ i),(f i,g i)),(e i,U i)))
      (fun i => Perch.unsorted (n₀ i) (h₀ i) (b₀ i) (f i) (g i) (e i) (U i))
      (fun i => price δ (N₀ i) (h₀ i) (Q₀ i)) := by
  let T := fun i => price δ (N₀ i) (h₀ i) (Q₀ i)
  let A := fun i => ((((n₀ i,b₀ i),h₀ i),(f i,g i)),(e i,U i))
  have q : Budget T := fun i => ((h i).funding d.le).budget
  have s := fun i => (h i).area d.le
  have p := Paid.input (F:=F) (a:=A) (T:=T)
  have n := p.fst.fst.fst.fst
  have r := p.fst.fst.fst.snd
  have w₀ := p.fst.fst.snd
  have a := p.fst.snd
  have cv := ((n.pair a.fst).pair a.snd).seq (prepared d.le h)
  have b := (a.fst.pair cv.fst).pair cv.snd

  have v := n.pair (b.pair ((w₀.pair n).pair (r.pair p.snd.fst)))
  exact (v.pair p.snd.snd).seq (wide_pay_sweep d (fun i => (h i).wide_right (c i) (t i)) e _)

end NR15.Root.Scale
