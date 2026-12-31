import NR53.BandsSeed
import NR53.InitLabPeriodChild
import NR53.RapidSource
import NR53.RescanState

/-! Interpret every saved level in the same real chart and with the actual physical pair labels. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Finset Front Phys Phys.Bands Phys.Bands.Level
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
    {n D d e u r m N t : ℕ} {x : Cabinet F} {h : Pile F} {i j k a b : Fin n}
open Matrix Skew Skew.Hubs Wedge
variable {C : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n}
  {s : Fin n → ℤ} {B : Plate F n} {P : FamilyOut F (Fin n)}

theorem from_data {U H : Type} [Fintype U] {G : Family F (Fin n) U}
    {R : Hubs G H} {T₀ : H → FamilyOut F (Fin n)} {V : Fin n → Fin n → F}
    (q : InputOK R x.1.1.1.1) (o : Ordered n x)
    (y : ∀ i, TrueDepth (piles n x i))
    (f : View C root (piles n x) (Wedge.home R) G.B V)
    (g : Loaded R s (evalAt n x.1.1.1.2) (piles n x) T₀)
    (l : ∀ i, s i % 2 = 1) (e : Phys.Reader.Binary root) : Verified x C root s := by
  have w := own q
  have a (i : Fin n) : label x i.val 0 = (Wedge.home R i).val := q.hub i
  refine ⟨w,o,y,?_,l,e⟩
  rintro j ⟨i,b⟩
  have z : Wedge.home R i = j := Fin.ext ((a i).symm.trans b.2)
  have v : Wedge.home R j = j := by rw [← z,f.fixed]
  have c : cell x 0 j = Phys.Reader.part (Wedge.home R) j := by
    ext i
    simp only [cell,Phys.Reader.part,Set.mem_ofPred_eq,zero_le,true_and,a,Fin.val_inj]
  have h : outside (n:=n) x 0 = evalAt n x.1.1.1.2 := by
    funext i
    simp [outside,priceAt,evalAt]
  unfold Branch
  rw [c,h]
  refine ⟨T₀ (R.ofAxis j),V,?_,f.trees _ v,?_⟩
  · rw [Phys.Reader.segment _ v]
    have b := g (R.ofAxis j)
    rw [show R.hub (R.ofAxis j) = j from v] at b
    exact b
  intro i u
  refine ⟨y i,?_⟩
  rw [leafPrice,startPrices,(Phys.printed q).1,show Wedge.home R i = j from u]
  rfl

theorem from_source {p b : ℕ} {A : Mat F r p} {J : Selection p}
    {S : Selection r} {w : Fin p → ℤ} {L : Prices r b}
    {U H : Type} [Fintype U] {G : Family F (Fin n) U} {R : Hubs G H}
    {P₀ : H → FamilyOut F (Fin n)} {f : Fin n → Prop} {a₀ : Fin n → Fin n}
    {g : ↥S → Fin n} {z : Depot F} {τ : Reprice.Task (Ordinary.Name p S) n}
    (q : Source A w J S τ C s z) (c : Branched.Chart A w J S L z R P₀ f a₀ g)
    (a : anchored z) : Verified (start z 0) C (Recording.label τ) s := by
  have t := q.raw c
  obtain ⟨_,v⟩ := t.visible
  unfold anchored at a
  rw [c.length] at a
  rw [← q.filed.trace.paint]
  exact from_data c.stack.root.data a t.depth v t.saved t.odd (Phys.Reader.binary τ)

/-! A live search exposes a certified forest without any extra semantic input. -/
def cabinet (z : State F) := start z.2.1.1 0

theorem from_current {a : Settings} {A : Mat F a.1.1 a.1.2}
    {w : Fin a.1.2 → ℤ} {L : Prices a.1.1 d} {z : State F} (q : Current a A w L z) :
    ∃ (τ : Reprice.Task (Ordinary.Name a.1.2 (live a z)) (width z))
      (C : Matrix (Fin (width z)) (Fin (width z)) F) (s : Fin (width z) → ℤ),
      Source A w (selected a z) (live a z) τ C s z.2.1.1 ∧
      Verified (cabinet z) C (Recording.label τ) s ∧
      Front.paint (width z) (cabinet z).1.1 = s ∧
      Branched.Names (layout τ) z.2.1.2.2 := by
  obtain ⟨n,τ,C,s,h,y,_⟩ := q.full.shared
  obtain ⟨M,_,_,_,_,_,_,_,_,_,_,c⟩ := q.full.ready
  have v : M = n := c.length.symm.trans h.filed.length
  subst M
  have e : width z = n := c.length
  subst n
  exact ⟨τ,C,s,h,from_source h c q.ordered,h.filed.trace.paint,y.names⟩

end NR53.Branched.Rescan.Period
