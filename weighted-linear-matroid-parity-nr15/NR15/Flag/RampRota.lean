import NR15.Flag.BayRegion
import NR15.Flag.CassetteStep
import NR15.Flag.RampWork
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

variable {a₀ a₁ b₁ ξ ξ₁ : Mix.Shelf} {H P Q : Mix.Reg F N}
    {G : Grid F} {B₀ : Mix.Form F N}

variable {D₂ : ℕ → Stroke F N} {T₂ : ℕ → Station.Node F N}
    {T'' : Tape F} {u : ℕ}
    (z : Chamber.Means δ p K R h S L J l)

open Cassette
variable {B' : Mem (Mix.Reg F N)}

variable {w : Cassette.Record F} {out : Hearth.Seal F} {tag : Cassette.History F}
    {ξ₀ : Mem ℕ} {M₀ : Ids} {d : Bool} {Ψ : ℕ → Dual F (Fin N → F)}
    {Z : TagTree.Array} {S₀ : Finset (Fin N)}

local notation "uid₀" => (fun i : Fin N => ξ₀ i.val)

variable {pick : Fold.Slot x → Fin N} {shelf : Rack.ListAt}
    {c : Bool} {e₁ : Fin N → F}
    {A₀ : Type} {view : A₀ → Bridge.Index × Bridge.Book F} {x₀ : A₀}


/-- Registry of immutable side arms. -/
structure Remote (K r : ℕ) (ξ : Mem ℕ) (Q : Mix.Reg F N) : Prop where
  valid : Mix.consistent Q
  quiet : ∀ c j v, Q c j v → j ∉ Zone.arms K r
  apart : ∀ c j v, Q c j v → ∀ i : Fin N, ξ i.val ≠ j

/-- Each column registered for the current step is either an immutable
side arm or a unique physical column added at exactly this step. -/
def Passengers (s : Fin N → ℤ) (ξ : Mem ℕ) (Q : Mix.Reg F N)
    (D : Finset (Fin N)) (P : Mix.Reg F N) :=
  ∃ V : Fin N → Fin N → F, P ≤ Foam.lines s ξ D V ⊔ Q

structure Rota (p : Level.Sound N x) (q : Fold.Slot x) (K : ℕ)
    (s : Fin N → ℤ) (ξ : Mem ℕ) (pick : Fold.Slot x → Fin N)
    (Q : Mix.Reg F N) (shelf : Rack.ListAt) (B' : Mem (Mix.Reg F N)) : Prop where
  key : ∀ i : Fin N, ξ i.val = Zone.physical K i.val
  remote : Remote K (Ridge.rank p q) ξ Q
  linked : Ridge.Linked p q pick
  exactAt : ∀ i < Ridge.finish p q,
    Foam.Exactly p (slotAt p q i) (B' i) (Rack.atIds shelf i)
  admissible : ∀ i < Ridge.finish p q, Passengers s ξ Q
    (Ridge.region p q pick (i+1) \ Ridge.region p q pick i) (B' i)

variable (ρ : Rota p q K s ξ₀ pick Q shelf B')
    (b₀ : i < Ridge.finish p q) (u₀ : B' i c j e₁)
    {c' : Bool} {e₂ : Fin N → F}

namespace Rota
include ρ
include b₀ u₀ in
theorem fresh (h : n ≤ i) (a : Fin N) (r : a ∈ Ridge.region p q pick n) :
    ξ₀ a.val ≠ j := by
  obtain ⟨_,h₁⟩ := ρ.admissible i b₀
  rcases h₁ c j e₁ u₀ with ⟨b,v,w,_⟩|e
  · intro t
    have f : a = b := Fin.ext (Nat.add_left_cancel
      ((ρ.key a).symm.trans ((t.trans w.symm).trans (ρ.key b))))
    apply (mem_sdiff.mp v).2
    exact f ▸ region_le ρ.linked h r
  exact ρ.remote.apart c j e₁ e a

include b₀ u₀ z in
theorem avoids : j ∉ Zone.arms K (Ridge.rank p q) := by
  obtain ⟨_,h₁⟩ := ρ.admissible i b₀
  rcases h₁ c j e₁ u₀ with ⟨b,v,w,_⟩|e
  · exact w ▸ z.outside ρ.key b
  exact ρ.remote.quiet c j e₁ e

include b₀ u₀ z in
theorem agrees (h : n ≤ i) (g : B' n c' j e₂) : e₁ = e₂ := by
  obtain ⟨V,m⟩ := ρ.admissible i b₀
  rcases h.lt_or_eq with e|rfl
  · obtain ⟨W,y⟩ := ρ.admissible n (h.trans_lt b₀)
    rcases y c' j e₂ g with ⟨a,l,t,_⟩|r
    · exact (ρ.fresh b₀ u₀ e a (mem_sdiff.mp l).1 t).elim
    rcases m c j e₁ u₀ with ⟨a,l,t,_⟩|w
    · exact (ρ.remote.apart _ _ _ r a t).elim
    exact ρ.remote.valid _ _ _ _ _ w r
  rcases m _ _ _ u₀ with ⟨a,l,t,_,rfl⟩|w <;>
    rcases m _ _ _ g with ⟨b,q,r,_,rfl⟩|g₀
  · exact congrArg V (z.injective ρ.key (t.trans r.symm))
  · exact (ρ.remote.apart _ _ _ g₀ a t).elim
  · exact (ρ.remote.apart _ _ _ w b r).elim
  exact ρ.remote.valid _ _ _ _ _ w g₀

include z in
theorem directory : Directory p q K J l s uid₀ shelf B' := by
  refine ⟨z.outside ρ.key,fun i t => (ρ.exactAt i t).records,
    fun i t => (ρ.exactAt i t).small,?_,fun _ h _ _ _ w => ρ.avoids z h w⟩
  rintro o t w c d j a b ⟨m,u,r⟩ ⟨n,e,g⟩
  rcases le_total (o+n) (o+m) with f|f
  · exact ρ.agrees z (by omega) r f g
  exact (ρ.agrees z (by omega) g f r).symm

theorem read (v : Recorded p q K J l n s ξ₀ B' T₀ D₀ w)
    (dom : (T₀ n).chart.dom = ↑(Ridge.region p q pick n))
    (data : view x₀ = ((shelf,S*h,l),w.1)) :
    Entry p q K J l h S s uid₀ shelf B' view n T₀ D₀ x₀ := by
  constructor
  · rw [data]
  · rw [data];exact v.toCourse
  · rw [data];exact v.stored
  · exact v.arrivals
  rw [dom]
  exact fun _ e b _ _ _ w => ρ.fresh b w e

end Rota
end NR15.Flag.Aux.Ramp
