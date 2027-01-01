import FastLDMI.Arms.Coordinates.Report

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.Coordinates
open Polar Dag Scalar

variable {I V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {d : Axis V} {h : V → V} {B : Matrix V V K} {s t u q : Finset V}
    {f r : V → K} {A : I → Site V K} {D E : Finset I} {v : V}
    {n m b : ℕ}

/-! # One-source search on the current compact table -/

theorem report_ok {p : Fin n → V} {R : Scan.State (Fin n) K} {y : Fin n → K}
    {G : Scan.Data (Fin n) K}
    (k : Frame h G.hub s p) (c : Clean h B s) (e : y = R.label G)
    (w : Survey G.hub (mat B p) univ (f ∘ p) (ScanView.site G R) (ScanView.roots R)) :
    (report p R y).result.OK h B s f := by
  constructor
  · rw [report_labels k.inj e,report_live]
    exact k.survey c w
  intro v
  rw [report_rest,report_labels k.inj e,report_live]
  constructor
  · intro t
    obtain ⟨i,m,rfl⟩ := mem_image.mp t
    refine ⟨k.mem _,fun j b a => ?_⟩
    obtain ⟨l,r,u⟩ := mem_image.mp a
    obtain rfl := k.inj u
    exact (mem_filter.mp m).2 ((ScanView.mem_site.mp r).symm ▸ b)
  rintro ⟨t,q⟩
  obtain ⟨i,rfl⟩ := k.onto t
  exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,fun a =>
    q _ a (mem_image_of_mem _ (ScanView.mem_site.mpr rfl))⟩,rfl⟩

def localAxis (m : ℕ) := Axis.fin m ⟨1,0,0,0⟩

def scanInit (m : ℕ) :=
  steps [.read,.jump,.read,.write,.read,.write] +
  m*steps [.read,.jump,.read,.add,.read,.write]

variable [DecidableEq K]

inductive Inspect (d : Axis V) (h : V → V) (B : Matrix V V K) (s : Finset V) (f : V → K) :
    Report V K (order d s).length → ℕ → Prop
  | go {R y t} : Scan.Compute (localAxis _) (part d h B s f) R y t →
      Inspect d h B s f (report (point d s) R y).result
        (scanInit s.card + (packed h B f (order d s)).time + t +
          (report (point d s) R y).time +
          steps [.read,.jump,.read,.jump,.read,.jump,.read,.jump,.read,.write])

omit [DecidableEq K] in
theorem clean_part (d : Axis V) (f : V → K) (c : Clean h B s) :
    Clean (part d h B s f).hub (part d h B s f).B univ := by
  rw [packed_mat]
  exact (frame d c.whole c.binary _ _).clean c

theorem inspected (d : Axis V) (f : V → K) (c : Clean h B s) :
    ∃ M t, Inspect d h B s f M t := by
  obtain ⟨R,y,t,p,_⟩ :=
    ScanView.compute (localAxis _) (clean_part d f c) (part d h B s f).c
  exact ⟨_,_,.go p⟩

theorem scan_bound {a c n t : ℕ}
    (x : a ≤ 100*(n+1)^2) (y : c ≤ 200*(n+1)^2) (z : t ≤ 42000*(n+1)^2) :
    scanInit n + a + t + c + 10 ≤ 43000*(n+1)^2 := by
  simp only [scanInit,steps,List.length_cons,List.length_nil]
  nlinarith

theorem Inspect.correct {M : Report V K (order d s).length}
    (k : Inspect d h B s f M m) (c : Clean h B s) :
    M.OK h B s f ∧ m ≤ 43000*(s.card+1)^2 := by
  cases k with
  | @go R y t z =>
    obtain ⟨R',y',t',w,u,e,q⟩ :=
      ScanView.compute (localAxis _) (clean_part d f c) (part d h B s f).c
    obtain ⟨rfl,rfl,rfl⟩ := Scan.unique_compute _ z w
    constructor
    · apply report_ok (frame d c.whole c.binary B f) c e
      rw [← packed_mat (h := h) (f := f),← packed_c (h := h) (B := B)]
      exact q
    have a := packed_time h B f (order d s)
    have b := report_time (point d s) R y
    rw [Fintype.card_fin,length_order] at u
    have aa := a.trans_eq (by rw [length_order] : 100*((order d s).length+1)^2 = 100*(s.card+1)^2)
    have bb := b.trans_eq (by rw [length_order] : 200*((order d s).length+1)^2 = 200*(s.card+1)^2)
    exact scan_bound aa bb u

end FastLDMI.Arms.Coordinates
