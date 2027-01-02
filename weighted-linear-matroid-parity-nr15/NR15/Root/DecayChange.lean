import NR15.Root.DecayFile

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Decay
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
open Cargo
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

variable {N r₀ p₀ q₀ p₁ q₁ p₂ q₂ : ℕ} {D₁ : Gate.Board}
    {permit : ℕ → Finset I → Prop}
    {R V H₀ R' V' H' G' : Finset ℕ}
    {e e' : ℕ → Role I F} {g g' : ℕ → ℕ}

variable {c c' c'' : Canvas F}



variable {A₀ A₁ A₂ T Z : Finset I} {l₀ : I} {k₀ : I → I}

variable (u : File K h ρ S U R V e)
    (a : File K h ρ (S ∪ Q) U R' V' e')
    (d : Successor h n R V V' e e')
include u a d

theorem kept (p : x ∈ S) : level h V' e' x = level h V e x := by
  obtain ⟨i,m,t,y⟩ := levels u p
  have z := d.fixed _ (u.sub m)
  rw [level_at a (d.sub m) (x:=x) (by rw [z];exact t),y,z]

theorem made (r : Disjoint S Q) (p : x ∈ Q) :
    ∃ i ∈ V', x ∈ (e' i).area ∧ level h V' e' x = height h (e' i).area ∧
      Simple h n (e' i).area := by
  obtain ⟨i,m,t,y⟩ := levels a (mem_union_right S p)
  refine ⟨i,m,t,y,(d.shape i m).resolve_left ?_⟩
  intro s
  rw [d.fixed _ (u.sub s)] at t
  exact disjoint_left.mp r (u.bounded _ s t) p

omit u a d in
theorem smaller (b : Q ⊆ Z) (s : Simple h (Q.card/2) T) : Simple h (Z.card/2) T :=
  s.imp_left (fun p => p.trans (Nat.div_le_div_right (card_le_card b)))

theorem smaller_level {h₀ : I → I} (z : n = Q.card/2)
    (r : Disjoint S Q) (p : x ∈ Q) (b : Q ⊆ Z)
    (y : ¬∃ x, UnitStar h₀ x Z) : level h V' e' x + 1 ≤ height h₀ Z := by
  subst n
  obtain ⟨i,_,m,q,v⟩ := made u a d r p
  rw [q]; exact height_drop y (smaller b v) ⟨x,m⟩

omit u a d in
theorem remove (v : File K h ρ T U R V e)
    (w : File K h ρ (T \ Q) U R' (below e Q V) e) (p : x ∈ T \ Q) :
    level h (below e Q V) e x = level h V e x := by
  obtain ⟨i,m,p,q⟩ := levels w p
  rw [q,level_at v (in_below.mp m).1 p]

end NR15.Root.Decay
