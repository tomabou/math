import FastLDMI.Arms.Frames
set_option maxHeartbeats 800000

/-! # Recovering the real support and the exhaustion certificate

This applies jointly to one-arm levels and to tied tiers. In the
short-batch case the recovered initial support already witnesses
exhaustion, even after a later fixed-terminal extension.
-/
open Finset LDMI
namespace FastLDMI.Polar.Layout
open FastLDMI.Arms

variable {T I G K : Type} [Fintype T] [DecidableEq T] [Fintype I] [DecidableEq I]
    [Fintype G] [DecidableEq G] [Field K] {J : G → Type}
    (L : Layout T I G K)

abbrev Ordered (J : G → Type) := Flags (Part L.group) (Ports L.heads K) J

def represent (S : Chart T I K) (A : Allowed L.group) (F : L.Ordered J) :=
  ∀ t, t ⊆ S.live → F.Exact (tests L.heads K) (L.arms t A)

def cheap (S : Chart T I K) (A : Allowed L.group) (n : ℕ) :=
  ∀ t d, S.tight t d → d.card ≤ n → L.allowed A d

def noMore (S : Chart T I K) (F : L.Ordered J) (t : Finset T) (j : ∀ i, J i) :=
  ∀ u, u ⊆ S.live → t ⊆ u → ∀ k, F.ge j k → L.gate u (F.virtual k) → u = t

def realSupport (F : L.Ordered J) (j : ∀ i, J i) := L.unpack (F.supports j)

structure Found (S : Chart T I K) (F : L.Ordered J) (t : Finset T) (j : ∀ i, J i) : Prop where
  live : t ⊆ S.live
  ok : L.gate t (F.virtual j)
  maximal : F.maxAt (L.gate t) j

variable {L} {S : Chart T I K} {t : Finset T} {A : Allowed L.group}
    {F : L.Ordered J} {j : ∀ i, J i} {d : Finset I} {n : ℕ}

namespace Found
variable (a : L.Found S F t j) (m : L.Models S) (h : L.represent S A F)
include a m h

theorem read :
    L.labels (L.realSupport F j) = F.supports j ∧
    L.allowed A (L.realSupport F j) ∧ S.tight t (L.realSupport F j) :=
  m.real_unpack a.live ((h t a.live).saturated (m.gate_context _) a.ok a.maximal).1

theorem maximal_allowed (ok : S.tight t d) (allow : L.allowed A d) (sub : L.realSupport F j ⊆ d) :
    d = L.realSupport F j := by
  have bits := (a.read m h).1
  have p := (m.real_iff a.live d).mpr ⟨allow,ok⟩
  have bigger := (L.labels_le).mpr sub
  rw [bits] at bigger
  have eq := (h t a.live).maximal (m.gate_context _) a.maximal p bigger
  rw [← L.unpack_labels d,eq]
  rfl

theorem saturated (full : ∀ u, S.tight t u → L.allowed A u) :
    S.saturated t (L.realSupport F j) :=
  ⟨(a.read m h).2.2,fun d ok sub => a.maximal_allowed m h ok (full d ok) sub⟩

theorem exhausted (cover : L.cheap S A n) (short : L.noMore S F t j)
    (sub : L.realSupport F j ⊆ d) : S.exhaustedAt t d n := by
  obtain ⟨bits,_,ok⟩ := a.read m h
  refine ⟨t,Subset.rfl,_,sub,ok,?_⟩
  intro u e aug small terms pairs
  have live := aug.1.1
  have bigger := L.labels_le.mpr pairs
  rw [bits] at bigger
  have p := (m.real_iff live e).mpr ⟨cover _ _ aug small,aug⟩
  obtain ⟨k,v,b,_⟩ := (h u live).expand (m.gate_context _) p bigger
  exact short u live terms k b v

end Found

namespace Models
variable (m : L.Models S) (h : L.represent S A F)
include m h

theorem allowed_iff [∀ i, Fintype (J i)] (live : t ⊆ S.live) :
    (∃ d, L.allowed A d ∧ S.tight t d) ↔ ∃ k, L.gate t (F.virtual k) := by
  rw [← (h t live).exists_iff (m.gate_context _)]
  constructor
  · rintro ⟨d,a⟩
    exact ⟨_,(m.real_iff live d).mpr a⟩
  rintro ⟨_,v⟩
  exact ⟨_,(m.real_unpack live v).2⟩

theorem exhausted_empty (cover : L.cheap S A n)
    (blocked : ∀ u, u ⊆ S.live → ∀ k, L.gate u (F.virtual k) → u = ∅) :
    S.exhaustedAt t d n := by
  refine ⟨∅,empty_subset _,∅,empty_subset _,Chart.tight_empty _,?_⟩
  intro u e aug small _ _
  have live := aug.1.1
  have p := (m.real_iff live e).mpr ⟨cover _ _ aug small,aug⟩
  obtain ⟨k,v⟩ := (h u live).lift (m.gate_context _) p
  exact blocked u live k v

end Models
end FastLDMI.Polar.Layout
