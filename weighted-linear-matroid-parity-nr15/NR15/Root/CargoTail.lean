import NR15.Root.CargoOpen

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Cargo
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
open Display Pile
variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {K : Matrix I I F} {S U W Q : Finset I} {h : I → I} {χ : I → Bool} {ι ρ : I → ℕ}
    {x y : I} {f : I → F} {L : Flag.Sequence I F}
    {A : Flag.Inventory F} {j₀ : Flag.Label F} {q : Section I F}
    {m n i j X r b t : ℕ} {ε : ℝ} {s s₀ : Stack}
    {wire : Wires.Flagged F} {own values : Mem ℕ} {paint : Mem Bool} {control : Mem F}
    {D : Port.Factors F} {J : Job F (TF.Request F) (Loom.Package F)} {l : List I}

variable {v : Desk F} {s₁ : Stack} {δ : 0 < ε} 

variable {B C : Gate.Board} {Y Y' : Display.Cards F} {z z' : Carrier.Notes F}
    {places : ℕ → Gate.Place} {G H : Finset ℕ}
open Hall Carrier

variable {N r₀ p₀ q₀ p₁ q₁ p₂ q₂ : ℕ} {a : ℕ} {D₁ : Gate.Board}
    {permit : ℕ → Finset I → Prop}
    {R V H₀ R' V' H' G' : Finset ℕ}
    {e e' : ℕ → Role I F} {g g' : ℕ → ℕ} {d : Deck}

variable {c c' c'' : Canvas F}

variable (w : Rack K h ρ ι χ S U W N permit v R V H₀ e g c p₀ q₀)
    (u : Open K h ρ ι χ W Q N permit ε X r v)
    (f₀ : Fits K h S U W V e Q)
    (p : tick c + Q.card < cap c)
include w u f₀ p

omit u p in
theorem Rack.tail (d : q.axes ⊆ Q)
    (later : Flag.Later K q.W (Q \ q.axes))
    (done : Sent K h ρ ι χ N permit v e e' g g' c c' q G p₀ q₀) :
    Fits K h (S ∪ q.axes) U W (V ∪ G) e' (Q \ q.axes) := by
  have y := w.packed.surface.sub
  have eq : S ∪ q.axes ∪ (Q \ q.axes) = S ∪ Q := by
    rw [union_assoc,union_sdiff_of_subset d]
  obtain ⟨n,p,l,z,rfl,a,_⟩ := done
  refine ⟨by rw [eq];exact f₀.yard,by rw [eq];exact f₀.free,?_,
    sdiff_subset.trans f₀.size,?_⟩
  · apply disjoint_left.mpr
    intro i b c
    exact (mem_union.mp b).elim (fun h => disjoint_left.mp f₀.off h (mem_sdiff.mp c).1)
      (mem_sdiff.mp c).2
  intro j b x v k q₀
  rcases mem_union.mp b with b|b
  · rw [domain,weight,a.agree _ (w.packed.size _ (y b))] at v
    exact f₀.wall _ b _ v _ (mem_sdiff.mp q₀).1
  exact a.pack.free b (by rw [crop_later];exact later) v q₀

omit w u f₀ p

def Simple (h : I → I) (n : ℕ) (Q : Finset I) :=
  Q.card ≤ n ∨ ∃ x, UnitStar h x Q

theorem simple_part (a : Section.Cert K h q) (b : Flag.Small n h q) :
    Simple h n q.axes := by
  cases q with
  | first => exact b.imp_right fun p => ⟨_,p⟩
  | second => exact .inr ⟨_,a⟩

structure Successor (h : I → I) (n : ℕ) (R V V' : Finset ℕ)
    (e e' : ℕ → Role I F) : Prop where
  fixed : ∀ i ∈ R, e' i = e i
  sub : V ⊆ V'
  shape : ∀ i ∈ V', i ∈ V ∨ Simple h n (e' i).area

theorem Successor.refl (h : I → I) (n : ℕ) (R V : Finset ℕ)
    (e : ℕ → Role I F) : Successor h n R V V e e :=
  ⟨fun _ _ => rfl,Subset.refl _,fun _ d => .inl d⟩

theorem Successor.prepend (y : G ⊆ R')
    (r : R ⊆ R') {e₀ : ℕ → Role I F} (v₀ : ∀ i ∈ R, e i = e₀ i)
    (a : Section.Cert K h q) (b : Flag.Small n h q) (z : Pack K h ρ (crop q) G e)
    (d : Successor h n R' (V ∪ G) V' e e') :
    Successor h n R V V' e₀ e' := by
  refine ⟨fun _ p => (d.fixed _ (r p)).trans (v₀ _ p),subset_union_left.trans d.sub,?_⟩
  intro i p
  rcases d.shape i p with u|u
  · rcases mem_union.mp u with h|h
    · exact .inl h
    rw [d.fixed _ (y h),z.area h,crop_axes]
    exact .inr (simple_part a b)
  exact .inr u

end NR15.Root.Cargo
