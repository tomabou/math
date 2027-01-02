import NR15.Root.Promotion

/-! Two-probe transfer through a rank-one interface. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Flag
open NR53 NR53.Skew Matrix Finset Schur
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I}
  
  {S T Q U : Finset I}


namespace Symbol
open NR15.DP Finset
variable {V R X Y P Q U₀ N : Finset ℕ}
    {A B : Columns F} {a b c d : Col F} {i j k n : ℕ} {r : F}


variable {L M : Log F} {t : Tag F} {e : Hint F} {S₀ : Option (Finset ℕ)}

variable {Z Z' Z₀ : Finset ℕ} {p : ℕ → Prop} {out : ℕ → Finset ℕ}

variable {H₀ : Log F} {D₀ W : Finset ℕ} {l : ℕ}

namespace Sheet
variable {x y z x₀ x₁ x₂ : Sheet F}

variable {D : Finset ℕ}

variable {J : Net.Plan} {η : ℕ → Finset I}

variable {v₀ : ℕ → I → F} {g₀ : I → F}

variable {a₀ b₀ : ℕ} {θ : ℕ → F}

variable {J₁ J₂ J₃ : Net.Plan}

variable {w : Sheet F} {k₀ : I}

variable {A₀ B₀ C₀ : Sequence I F} {u₀ : Note I F}

variable {f₀ : I → F} {ρ : I → ℕ} {D₁ E₁ : Sequence I F}
  {C : Block I F} {l₀ : I} {u U₁ : List I}
  {Rₚ : Real I (PathList I F)} {Uₚ : Cards I (PathList I F)} {T₁ : PathList I F}

open NR15.Flag.Ordered.TF (priorSpan emitted Delivery Primary Finishes)
open Submodule

theorem included (e : A₀ = B₀ ++ C₀) (p : Fin A₀.length) (m : B₀.length ≤ p.val) :
    covered B₀ ≤ priorSpan A₀ p := by
  rw [before]
  subst A₀
  rw [List.take_append, List.take_of_length_le m]
  exact splice _

structure Venue (K : Matrix I I F) (h : I → I) (f : I → F) (ρ : I → ℕ)
    (heavy : I → Prop) (x : Sheet F) (R V X D : Finset ℕ)
    (v : ℕ → I → F) (η : ℕ → Finset I) : Prop where
  domain : Canvas R V X D x v
  full : Full x D v
  cap : x.potential ≤ Fintype.card I

structure Slot (K : Matrix I I F) (h : I → I) (f : I → F) (ρ : I → ℕ)
    (heavy : I → Prop) (R V X D : Finset ℕ) (v : ℕ → I → F) (η : ℕ → Finset I)
    (x : Sheet F) (J : Net.Plan) (y : Sheet F) (L : Log F)
    (i j : ℕ) (z : Sheet F) (M : Log F) (J₂ : Net.Plan) (w : Sheet F) (H : Log F)
    (k : I) : Prop where
  site : Event X D x J y L i j z M
  place : Venue K h f ρ heavy x R V X D v η
  named : Named x D (J ++ [(i,j)])
  tag : Key v j k
  terminal : Shut K h f x v η R V (J++[(i,j)]) k
  previous : ∀ a, heavy a → ρ k < ρ a → Shut K h f x v η R V J a
  rest : Course X D z J₂ w H

def assemble (x w : Sheet F) (v : ℕ → I → F) (η : ℕ → Finset I)
    (L : Log F) (i : ℕ) (M H : Log F) := sequence x w v η (L ++ (raises {i} M ++ H))

variable {heavy : I → Prop}
  (o₀ : Slot K h f₀ ρ heavy R V X D v₀ η x J y L i j z M J₂ w H₀ k₀)
include o₀

local notation "prev" => sequence x y v₀ η L
local notation "here" => sequence x w v₀ η (raises (Singleton.singleton i) M)
local notation "later" => sequence x w v₀ η H₀
local notation "assembled" => assemble x w v₀ η L i M H₀

theorem Slot.split : assembled = prev ++ (here ++ later) := by
  rw [assemble,sequence_merge,sequence_merge,
    o₀.site.prior.stable o₀.site.issued (o₀.site.ext.trans o₀.rest.ext)]

theorem Slot.stamp : ∃ p, Stamp K h f₀ assembled k₀ p y z i j v₀ L.length M.length := by
  have u := o₀.site
  have d := u.concludes o₀.terminal o₀.rest o₀.place.domain o₀.named
  have c := o₀.tag.other _ u.low.ne
  have t : y.link i ∈ z.lead → v₀ (y.link i) ∉ covered (prev ++ here) := by
    intro p
    have a := o₀.place.domain.visible (η:=η) u.finish.script o₀.place.full o₀.place.cap p u.receiver
    rwa [← u.finish.stable u.issued o₀.rest.ext,sequence_merge,
      u.prior.stable u.issued (u.ext.trans o₀.rest.ext)] at a
  obtain ⟨p,m⟩ := (u.seat o₀.rest o₀.tag η).stamp d o₀.split c t
  rw [show (prev).length = _ from List.length_map _,
    show (here).length = _ from List.length_map _,length_raise] at m
  exact ⟨p,m⟩

theorem Slot.prior : EarlierArm K h f₀ ρ heavy assembled k₀ := by
  rw [o₀.split]
  have n : Named x D J := fun _ m => o₀.named _ (List.mem_append_left _ m)
  exact (o₀.site.seat o₀.rest o₀.tag η).earlier fun k t q =>
    (o₀.previous k t q).foot o₀.place.domain n o₀.site.prior

theorem Slot.proportion (p : Fin (assembled).length) (m : L.length ≤ p.val)
    (o : l ∈ x.named) (t : y.link l = y.link i)
    (u : n ∈ normal X) (v : x.cols (y.link i) n ≠ 0) :
    v₀ l - ratio x.cols l (y.link i) n • v₀ (y.link i) ∈ priorSpan assembled p := by
  have d : (prev).length ≤ p.val := by
    unfold sequence; rwa [List.length_map]
  exact included o₀.split p d
    (o₀.place.domain.relation o₀.site.prior.script o o₀.site.receiver t u v)

end Sheet
end Symbol
end NR15.Root.Flag
