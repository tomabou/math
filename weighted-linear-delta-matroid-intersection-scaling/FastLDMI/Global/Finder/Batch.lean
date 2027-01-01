import FastLDMI.Global.Finder.Answer

/-! # Capped search and physical resolution, under the same charged execution -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Finder
open Polar Bundle Arms Arbor
noncomputable section

variable {T I G V K : Type} [Fintype T] [Fintype I] [Fintype G] [Fintype V]
    [DecidableEq T] [DecidableEq I] [DecidableEq G] [DecidableEq V] [Field K]
    {F : Chart T I K} {x : Bed (Axes T I) K} {L : Matrix (Axes T I) (Axes T I) K}
    {a : Surface (plant F) All x L} {s : Shelf a.ports K}
    {D d : Finset (Axes T I)} {w : Finset I} {t : Finset T} {goal b n : ℕ}

open Scaling
namespace Batch
open EmitWire
variable {A : Type} [DecidableEq K]
    (tt : Axis T) (ii : Axis I) (ll : Axis (Axes T I))
    (ord : Query.Ordinary T (Axes T I) K)
    (res : Task (A × Finset (Axes T I)) (Finset (Axes T I)))
    {h : A} {q : Finset (Axes T I)} {v w₀ : ℕ}

abbrev Plain (T I K A : Type) :=
  Slots (Axes T I) × Matrix (Axes T I) (Axes T I) K × A × Finset T × ℕ
abbrev Result (T I : Type) := Finset T × Finset I × ℕ

/-- Compose the metered construction, ordinary parity search, retrieval of selected labels,
payload resolution and scalar output pass. The remaining costs are projections, call frames
and argument formation. -/
def task : Task (Plain T I K A) (Result T I) :=
  fun u y cost =>
    let m := install tt ll u.1 u.2.1
    ∃ t d c z e,
      ord (m.val,u.2.2.2) (t,d) c ∧
      let tips := tips ll u.1 K d
      res (u.2.2.1,tips.val) z e ∧
      let f := finish tt ii t z
      y = f.val ∧ cost = m.time+c+tips.time+e+f.time+
        (2+2+2+1+2+2+2+4+1+2+2+2+1+2+2+2+4+1+1+1)

theorem det (u : Task.Deterministic ord) (v : Task.Deterministic res) :
    Task.Deterministic (task tt ii ll ord res) := by
  rintro x y y' c c' ⟨t,d,p,z,e,k,g,rfl,rfl⟩ ⟨t',d',p',z',e',k',g',rfl,rfl⟩
  obtain ⟨eq,rfl⟩ := u k k'
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  obtain ⟨rfl,rfl⟩ := v g g'
  exact ⟨rfl,rfl⟩

def fee := 4000*(tt.len+ii.len+2*ll.len+1)^2

theorem execute
    (selected : Query.Selected (wire s) F.live goal t d b)
    (a₀ : Task.Under ord (wire s,F.live,goal) (t,d) v)
    (a₁ : Task.Under res (h,s.ranking.toTrack.top d) (resolvedAxes s d) w₀) :
    Task.Under (task tt ii ll ord res) (s.slots,dense s,h,F.live,goal)
      (t,resolved s d,b) (fee tt ii ll + v + w₀) := by
  obtain ⟨c,k,p⟩ := a₀
  obtain ⟨e,g,r⟩ := a₁
  refine ⟨_,⟨t,d,c,resolvedAxes s d,e,?_,?_,?_,rfl⟩,?_⟩
  · change ord ((install tt ll s.slots (dense s)).val,F.live,goal) _ _
    rwa [install_val,rearranged]
  · change res (h,(tips ll s.slots K d).val) (resolvedAxes s d) _
    rwa [tips_val,s.top]
  · rw [finish_val,selected.gain,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    rfl
  have m := install_time tt ll s.slots (dense s)
  have l := tips_time ll s.slots K d
  have f := finish_time tt ii t (resolvedAxes s d)
  simp only [fee]
  ring_nf at m l f ⊢
  omega

end Batch

end
end FastLDMI.Global.Finder
