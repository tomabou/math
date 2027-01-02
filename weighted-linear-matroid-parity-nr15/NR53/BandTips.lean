import NR53.BandLabels
import UMP.HIShellDecodeRead

/-! Recover the final representatives of all groups. A support is
queried only at one input column at a time. A group is never compared
by comparing two arrays. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ladder.Bands
open Finset UMP.HI.Face.Stair UMP.HI.Face.Stair.Layout
open UMP.Root.UnitStep.Stack
variable {I W F : Type} {n r a b : ℕ} {L st tip : I → ℕ} {m : Menu I n}
  {Z : Finset (Fin r)}
variable {q : Catalog} {code : I → ℕ} {p : Index L m} {out : Output}

def later (u v : Tag) : Bool :=
  v.1 && decide (u.2.1 = v.2.1) && decide (u.2.2.1 + 1 = v.2.2.1)

def stale (x : Indexing) : Mem Bool :=
  tab false (batchSize x) fun i =>
    flagged (batchSize x) (fun j => later (atTag x i) (atTag x j))

def member (u : Tag) (dead : Bool) (i : ℕ) := u.1 && !dead && u.2.2.2 i

def marked (x : Indexing) (n : ℕ) : Mem Bool :=
  tab false n fun i =>
    flagged (batchSize x) (fun j => member (atTag x j) (stale x j) i)

variable {U : Finset (Index L m)} {x : Indexing}

theorem Reads.superseded (h : Reads code x U) (inj : Function.Injective code)
    {i : ℕ} (hi : i < batchSize x) (ref : Refers code (atTag x i) p) :
    stale x i = true ↔ ∃ q ∈ U, p.1 = q.1 ∧ offset p + 1 = offset q := by
  rw [stale,tab_in _ _ hi,flagged_iff]
  simp only [later,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨j,hj,⟨⟨ok,e⟩,r⟩⟩
    obtain ⟨q,hq,a⟩ := h.valid _ hj ok
    rw [ref.key,a.key] at e
    rw [ref.rank,a.rank] at r
    exact ⟨q,hq,inj e,r⟩
  · rintro ⟨q,hq,e,r⟩
    obtain ⟨j,hj,a⟩ := h.covers q hq
    exact ⟨j,hj,⟨a.ok,by rw [ref.key,a.key,e]⟩,by rw [ref.rank,a.rank,r]⟩

variable [DecidableEq I]

theorem Reads.mark (h : Reads code x U) (inj : Function.Injective code)
    (i : Fin n) : marked x n i.val = true ↔ i ∈ tips U := by
  rw [marked,tab_in _ _ i.isLt,flagged_iff,tips,mem_biUnion]
  simp only [member,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true]
  constructor
  · rintro ⟨j,hj,⟨⟨ok,live⟩,yes⟩⟩
    obtain ⟨p,hp,a⟩ := h.valid _ hj ok
    refine ⟨p,hp,?_⟩
    rw [ite_eq_right (fun c => live ((h.superseded inj hj a).mpr c))]
    exact (a.label i).mp yes
  · rintro ⟨p,hp,yes⟩
    obtain ⟨j,hj,a⟩ := h.covers p hp
    split at yes
    next => exact (notMem_empty _ yes).elim
    next c => exact ⟨j,hj,⟨a.ok,fun e => c ((h.superseded inj hj a).mp e)⟩,(a.label i).mpr yes⟩

end NR53.Ladder.Bands
