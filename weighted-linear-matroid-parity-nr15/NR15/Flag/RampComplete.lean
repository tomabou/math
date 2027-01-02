import NR15.Flag.RampResume
import NR15.Flag.RampSolve
import NR15.Flag.CascadeSolve
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Ramp
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR15.Run
open Finset Module NR15.Flag.Numerical NR15.Flag.Ordered
open NR15.Root NR15.Tier Station Station.Menu
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {N K J m M n t i j k l h r o e L S R : ℕ}
    {x : Cabinet F} {p : Level.Sound N x}
    {q q₀ q₁ : Fold.Slot x}
    {s : Fin N → ℤ} {uid : Fin N → ℕ} {E : Pullback F N}
    {U : Type} {Y : Publication F N (Fin m)} {τ : Reprice.Task U N} {f : Fin m → U}
    {A : Matrix (Fin N) (Fin N) F} {pay : Fin m → ℤ} {alt : NR53.Skew.Alt A}
    {a b : Chamber.Cell F N m} {V : Page F} {D : Stroke F N}
    {B C : Station.Node F N}

variable {T₀ : ℕ → Station.Node F N} {D₀ : ℕ → Stroke F N}
    {W : Mem (Page F)}

open Ridge
variable {X Y₀ : Debt.Rule} {α β M₀ : ℕ}
    {T T' : Tape F} {T₁ : ℕ → Station.Node F N} {D₁ : ℕ → Stroke F N}
    {δ : ℝ}

variable {a₀ a₁ b₀ b₁ ξ ξ₁ : Mix.Shelf} {H P Q : Mix.Reg F N}
    {G : Grid F} {B₀ : Mix.Form F N}

variable {D₂ : ℕ → Stroke F N} {T₂ : ℕ → Station.Node F N}
    {T'' : Tape F} {u : ℕ}
    (z : Chamber.Means δ p K R h S L J l)

open Bridge
variable {A₀ : Type} {a₁' : Rack.ListAt} {c : Bool}
    {ι : Type} {w : ι → ℝ} {d : ℝ}

variable {B' : Mem (Mix.Reg F N)} {view : A₀ → Index × Bridge.Book F}
    {run : Cascade.Act F A₀}
    {x₀ x₁ x₂ : A₀}
    {Inv : ℕ → (ℕ → Station.Node F N) → (ℕ → Stroke F N) → A₀ → Prop}


def lead (view : A₀ → Index × Bridge.Book F) (u : Cascade.Call F × A₀) :
    Resume.Request F :=
  ((0,u.1.1,u.1.2.1,u.1.2.2),view u.2)

def complete (δ : ℝ) (view : A₀ → Index × Bridge.Book F) (run : Cascade.Act F A₀) :
    Row (Cascade.Call F × A₀) A₀ :=
  fun a b t => ∃ G' d e, Resume.Block δ (lead view a) G' d ∧
    Cascade.Solve run (Bridge.move view δ) ((a.1.1,a.1.2.1,G'),a.2) b e ∧ d+e ≤ t

theorem paid_complete (x : 0 < δ) (f : Fixed F view) (h : Bill F run) :
    Bill F (complete δ view run) := by
  apply Bill.uniform
  intro I a b T g
  choose G' d e q m y using g
  have p (i) : 1 ≤ d i := (q i).1
  have z (i) : 1 ≤ e i := (m i).one_le
  have v : Budget T := by intro i;linarith [p i,z i,y i]
  let u := Fixed.var (F:=F) (X:=Cascade.Call F × A₀)
  have r : Fixed F (lead view) :=
    (((Fixed.num 0).pair (u.fst.fst.pair u.fst.snd)).pair (u.snd.seq f))
  have g' := (r.paid a v).seq
    (((Resume.paid_block x).paid q).mono (U:=T) (by intro i;linarith [z i,y i]))
  have s := u.paid a v
  exact ((s.fst.fst.pair (s.fst.snd.fst.pair g')).pair s.snd).seq
    (((Cascade.solve h (Bridge.paid f x)).paid m).mono (U:=T)
      (by intro i;linarith [p i,y i]))

namespace System
variable (v : System δ p q K R h S L J l s uid a₁' B' B₀ view Inv run)
include v

local notation "cost₀" => (price δ K R h S L p q)
local notation "toll₀" => (toll δ K R h S L p q)

theorem start_suffix (st : Inv t T₀ D₀ x₀)
    (g : t+n ≤ Ridge.finish p q)
    (w : Moor.Active B₀ (Rack.scope B' 0 (t+n)) (Moor.current s uid T₀ 0) G) :
    ∃ G', Resume.Block δ (lead view ((t,n,G),x₀)) G' (toll₀ (law D₀) 0 t n) ∧
      Moor.Active B₀ (Rack.scope B' t n) (Moor.current s uid T₀ t) G' := by
  have bound : 1 ≤ toll₀ (law D₀) 0 t n := toll_one v.means
  by_cases j : t=0
  · subst t
    rw [Nat.zero_add] at w
    exact ⟨G,⟨bound,by simp [lead]⟩,w⟩
  obtain ⟨G',d,h'⟩ := v.reopen (o:=0) (t:=t) (n:=n) (T₁:=T₀) (D₁:=D₀) (x₁:=x₀) (by rwa [Nat.zero_add])
    (by rwa [Nat.zero_add]) (Nat.pos_of_ne_zero j) w
  rw [Nat.zero_add] at h'
  exact ⟨G',⟨bound,by simpa [lead,j] using d⟩,h'⟩

theorem close (st : Inv t T₀ D₀ x₀)
    (m : n ≤ 2^u) (g : t+n ≤ Ridge.finish p q)
    (w : Moor.Active B₀ (Rack.scope B' 0 (t+n)) (Moor.current s uid T₀ 0) G) :
    ∃ T₁ D₁ x₁, Inv (t+n) T₁ D₁ x₁ ∧
      Preserve t T₀ T₁ D₀ D₁ (view x₀).2.1 (view x₁).2.1 ∧
      complete δ view run ((t,n,G),x₀) x₁
        (toll₀ (law D₀) 0 t n + cost₀ (law D₁) u t n) := by
  obtain ⟨G',t₁,r₁⟩ := v.start_suffix st g w
  obtain ⟨T₁,D₁,x₁,h₁,k₁,l₁⟩ := v.solve st m g r₁
  exact ⟨T₁,D₁,x₁,h₁,k₁,G',_,_,t₁,l₁,le_rfl⟩

end System
end NR15.Flag.Aux.Ramp
