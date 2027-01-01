import FastLDMI.Arms.Packed
import FastLDMI.Arms.Recovery
set_option maxHeartbeats 1300000

/-! # Scalar assembly for the search on ordinary pairs -/
open Finset LDMI Sum Matrix
namespace FastLDMI.Arms.Emit
open FastLDMI.Micro Polar

variable {T I G L A K : Type} [Field K] [DecidableEq K]
    (tt : Axis T) (ii : Axis I) (gg : Axis G) (ll : Axis L)
    {n : ℕ} {f : A × (Labels T I → K) → (L → K)}

abbrev Input (T I G L A K : Type) :=
  Data G L × (G → Labels T I) × A × RowData (Labels T I) K

def initial (x : Input T I G L A K) : Setup T (Labels T I) L A × RowData (Labels T I) K :=
  ((Sum.inl,x.2.1 ∘ x.1.1,x.2.2.1),x.2.2.2)

def assist (A K : Type) [Field K] [DecidableEq K] (I : Type) :
    Code K (100*(tt.len+ll.len+1)) (initial (T := T) (L := L) (K := K) (G := G) (I := I) (A := A)) := by
  let q := Code.input K (Input T I G L A K)
  let i := Code.right K (Input T I G L A K) T
  let j := Code.right K (Input T I G L A K) L
  let y := Code.tab tt (i.inl (I ⊕ I))
  let z := Code.tab ll ((q.last.first.fst L).atIdx gg ((q.first.first.fst L).atIdx ll j))
  refine Code.cap ((y.pair (z.pair q.last.last.first)).pair q.last.last.last) ?_
  simp only [Atom.time]; ring_nf; omega

variable [DecidableEq G]

noncomputable def assemble (f : A × (Labels T I → K) → (L → K))
    (x : Input T I G L A K) : Mat (Axes T L) K :=
  (track x.1).wire (evaluate (pack f) (initial x))

def width := tt.len+ii.len+ll.len+1

noncomputable def build (c : Code K n f) :
    Code K (500000*(n+width tt ii ll)*width tt ii ll) (assemble (G := G) f) := by
  let u := axis tt ll
  let v := axis tt ii
  let a := program tt ll v c
  let b := (assist tt gg ll A K I).seq (compute u v a)
  let p := Code.input K (Input T I G L A K)
  refine Code.cap ((p.first.pair b).seq (write tt gg ll K)) ?_
  simp only [Atom.time,width,u,v,axis,Axis.len,Axis.indices,List.length_append,List.length_map]
  ring_nf
  omega

variable [Fintype T] [Fintype I] [Fintype G] [DecidableEq T] [DecidableEq I]
    {J : G → Type} {U : Polar.Layout T I G K} {a : Ranking G L J}
    {C : Panel U.heads a.group K} {x : A}

def input (U : Polar.Layout T I G K) (a : Ranking G L J) (x : A) : Input T I G L A K :=
  ((a.group,a.level),(fun i => (U.heads i).val),x,U.q,U.B)

omit [DecidableEq K] in
theorem assemble_eq (h : applies f x (endpoint C)) :
    assemble f (input U a x) = a.toTrack.wire (U.base C) := by
  unfold assemble initial input
  dsimp only [Function.comp_def]
  rw [evaluate_eq (pack_ok h Sum.inl)]
  rfl

theorem build_run (c : Code K n f) (h : applies f x (endpoint C)) :
    ∃ t, (build tt ii gg ll c).run (input U a x) (a.toTrack.wire (U.base C)) t ∧
      t ≤ 500000*(n+width tt ii ll)*width tt ii ll := by
  exact ⟨_,⟨(assemble_eq h).symm,rfl⟩,(build tt ii gg ll c).bounded _⟩

end FastLDMI.Arms.Emit
