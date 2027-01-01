import FastLDMI.Global.Signal.Spent

/-! # Following a real exchange through a stored positive-edge operation -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Signal
open Polar Bundle Arms Arbor Finder Badge
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P : Input V K} {B L M A : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C : V → Prop} {h i j : V} {e : U → V} {g : W → V} {k b c : U}
    {φ : V → K} {l : ℤ} {u : Record U K} {w : Record W K}
    {X Y : Info V K} {heads : Heads (NamesAt x e)} {o : W ≃ U} {s : Slots U}
    {D : Finset V} {J : Finset U} {E : Finset W}

open Finder.Pressure Finder.Shadow Delivery Finder.Inventory
variable {income β γ : ℕ} {Z : Wave W} {τ : Test W} {d : U → W} {raw : W → V}
    {m : Heavy.Machine U K} {p : U} {v : V} {y : U}

variable (f : Fork C X Y e k p x φ l s u m.price)
    (z : Heavy.Problem s (X.contact x e) (X.probe x e k φ) b (X.price ∘ e) (x.q (e k)))
    (a : Heavy.Issued k s (X.contact x e) (X.probe x e k φ) b (X.price ∘ e) (x.q (e k)) u m γ)
    (flow : Heavy.Flow k s (X.contact x e) (X.probe x e k φ) b (X.price ∘ e) (x.q (e k)) u m)
    (t : Charges τ d s (X.price ∘ e) (x.q (e k)) l m)
    (r : ∀ j, raw (d j) = e j)



def Leads (P : Input V K) (C : V → Prop) (h : V) (q : V → ℤ) (L : Matrix V V K)
    (X : Info V K) (D : Finset V) (raw : W → V) (out : Wave W) :=
  ∃ i, Token P C h q L X D i ∧ i ≠ h ∧ out = signal raw X h i

def Active (C : V → Prop) (D : Finset V) := ∃ i ∈ D, C i

structure Passes (P : Input V K) (C : V → Prop) (h : V) (q : V → ℤ) (M : Matrix V V K)
    (Y : Info V K) (x : Bed V K) (L : Matrix V V K) (X : Info V K)
    (D : Finset V) (raw : W → V) (b : V) (τ : Test W) : Prop where
  enter : ∀ out, Leads P C h q M Y D raw out → Ticket (blank W) τ 0 out
  step : ∀ out, Leads P C h q M Y D raw out →
    ∀ j, Active (region C x.m j) D →
      ∃ v, Leads P (region C x.m j) j x.q L X D raw v ∧
        (j = b → Ticket v τ (paid D C x.m b) out)

theorem Ticket.mono {i j : Wave W} {m n : ℕ} (p : Ticket i τ m j) (h : m ≤ n) :
    Ticket i τ n j := by
  intro L y g
  exact (p L y g).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _)

include f z a flow t r in
theorem advances (c : Ready P C x L X) (b₀ : Branch P C (e k) q M l φ x L)
    (al : Alt P.mat) (n : Honest P) :
    Passes P C (e k) q M Y x L X D raw (e b) τ := by
  constructor
  · rintro _ ⟨i,_,_,rfl⟩
    exact Signal.start τ 0 raw Y (e k) i
  rintro _ ⟨i,w,ni,rfl⟩ j ⟨v,vD,cv,vj⟩
  obtain ⟨i,rfl⟩ := f.span.fill _ w.mem
  obtain ⟨J,h,p⟩ := pass f.stamp c b₀ f.span rfl f.layout a.toCorrect al n w
    (f.span.inj.ne_iff.mp ni)
  obtain ⟨y,yJ,yv⟩ := p.through v vD cv
  have yj := yv.trans vj
  have hy : Token P (region C x.m j) j x.q L X D (e y) := by
    rw [← yj]; exact p.chosen _ yJ
  have ne : e y ≠ j := by
    intro e'
    have f' : Solved P (region C x.m j) j x.q L X := by rw [← vj];exact c v cv
    have g := b₀.low.faces v cv
    rw [vj] at g
    exact (hy.empty f' (fun u _ p => embedded al n g u p)).mp e' ⟨v,vD,cv,vj⟩
  refine ⟨_,⟨_,hy,ne,rfl⟩,?_⟩
  rintro rfl
  have hub := f.span.inj ((f.layout.hub y).trans yj)
  exact (bill f z a flow t r b₀.positive (f.span.inj.ne_iff.mp ni) yJ hub h).mono
    (spent p h.1 f.layout f.span _)

end
end FastLDMI.Global.Signal
