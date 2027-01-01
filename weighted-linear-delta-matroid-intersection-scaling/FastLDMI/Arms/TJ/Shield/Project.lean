import FastLDMI.Arms.TJ.Cull.Main
import FastLDMI.Arms.TJ.Shield.Flat

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace Shield

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {d : Axis V} {h m : V → V} {B : Matrix V V K} {A H : Site V K}
    {s t D : Finset V} {g f x y r : V → K} {i j : V}
    {k n q c : ℕ} {F : TF.Book V K n} {p : Fin n} {E : TF.Engine V K}
    {G : TF.Book V K n} {e : Fin n} {Q : V → ℤ} {a : K}
    {u : ℕ → Bool}

variable {I : Type} [Fintype I] [LinearOrder I] {C : Board I K}
    {L A J U : Finset I} {φ ψ : I → I} {v : I → V → K} {d : I → Finset V}
    {l r : List (Label I K)} {w t : Label I K} {ρ η : I → K}
    {F : TF.Book V K l.length} {p : Fin l.length} {y : Cull.Reply I K}

structure Image (D : Finset V) (v : I → V → K) (U : Finset I) : Prop where
  restrict : ∀ r, blank D r → Cull.Allowed U (TF.row v r)
  extend : ∀ ρ, Cull.Allowed U ρ → ∃ r, blank D r ∧ TF.row v r = ρ

def Found (r : List (Label I K)) (x : Term I K) :=
  ∃ w ∈ r, w.2.f = x

theorem lead_unique (a : Leading ρ t l) (b : Leading ρ w l) : t = w := by
  induction a with
  | head n =>
    cases b with
    | head => rfl
    | skip g => contradiction
  | skip g _ ih =>
    cases b with
    | head => contradiction
    | skip _ m => exact ih m

theorem detected (z : Cull.Selection (Cull.Allowed U) l r) (k : Cull.Allowed U ρ)
    (a : Leading ρ w l) : w ∈ r := by
  have q : ¬QuietList ρ r := fun y => a.ne ((z.quiet ρ k).mp y w a.mem)
  obtain ⟨t,b⟩ := Leading.exists q
  exact (lead_unique (z.first _ k _ b) a) ▸ b.mem

theorem witness (z : Cull.Selection (Cull.Allowed U) l r) (m : w ∈ r) :
    ∃ ρ, Cull.Allowed U ρ ∧ Leading ρ w l := by
  obtain ⟨a,b,e⟩ := List.append_of_mem m
  obtain ⟨ρ,k,u,n⟩ := z.use _ _ _ e
  refine ⟨ρ,k,z.first _ k _ ?_⟩
  rw [e]
  classical
  exact Cull.Result.prepend u (.head n)

theorem find (z : Cull.Selection (Cull.Allowed U) l r)
    (a : Image D v U) (g : Sheet C v d l F) (b : ∀ i, ∃ r, F.starts r i) :
    Found r (l.get p).2.f ↔ accepts D F p := by
  constructor
  · rintro ⟨w,m,y⟩
    obtain ⟨ρ,k,h⟩ := witness z m
    obtain ⟨x,u,rfl⟩ := a.extend ρ k
    obtain ⟨i,j⟩ := Book.exists_first (F:=F) (r:=x) (fun e =>
      h.ne (by rw [y,←g.dot,e]))
    have e := (congrArg (fun w : Label I K => w.2.f)
      (lead_unique (g.lead j) h)).trans y
    have d : i = p := by
      rcases lt_trichotomy i p with v|rfl|v
      · obtain ⟨r,t⟩ := b p
        exact (t.2 (by rw [g.dot,←e,←g.dot,t.1 _ v])).elim
      · rfl
      exact (j.2 (by rw [g.dot,e,←g.dot,j.1 _ v])).elim
    exact ⟨x,u,d ▸ j⟩
  rintro ⟨x,u,f⟩
  exact ⟨_,detected z (a.restrict x u) (g.lead f),rfl⟩

theorem select_valid (h : Cull.Valid A L φ J ψ U l y) :
    Cull.Selection (Cull.Allowed U) l y.keep :=
  ⟨h.sub,h.quiet,h.first,h.use⟩

end Shield

end
end FastLDMI.Arms.TJ
