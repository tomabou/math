import FastLDMI.Audit.Price.Reserve

/-! # Reading the full initial and final nodes and all commands directly from the call tree -/

open LDMI
namespace FastLDMI.Audit.Price
open Envelope Reduction Reduction.Physical Whole Global Numeric Numeric.Dispatch History CallTree
noncomputable section
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3600
set_option maxHeartbeats 600000

variable {K : Type} [Field K] [DecidableEq K] {n x y W : ℕ} {m i : ℕ}
    {p : Global.Bank m i K} {q : Core n x y K}

structure Segment (p : Global.Bank m i K) where
  start : Numeric.Entry.ChartNode m i (Raw.Page m i K)
  actions : List (Command (Raw.machine p))
  finish : Numeric.Entry.ChartNode m i (Raw.Page m i K)

theorem mk_eq {x y u v l r} (a : x = y) (b : l = r) (c : u = v) :
    (Segment.mk x l u : Segment p) = Segment.mk y r v := by
  cases a;cases b;cases c;rfl

def sectionOf (j : Page p) : Segment p :=
  ⟨Raw.lower Labeled.raw j.start,itinerary j,Raw.lower Labeled.raw j.last⟩

def piece : Expanded (seat n x y q) → Option (Segment q)
  | .reduction _ | .scaling _ => none
  | .first _ d => some ⟨d.start.output,commands d.numerical,d.last⟩
  | .next _ d => some ⟨d.start.output,commands d.numerical,d.last⟩

def segments (f : Forest (seat n x y q)) : List (Segment q) := f.filterMap piece

theorem segments_eq {f : Forest (seat n x y q)} {s : List (Page q)}
    (h : List.Forall₂ (Matches (Logger.room _)) (control (forget f)) s) :
    segments f = s.map sectionOf := by
  induction f generalizing s with
  | nil =>
    change List.Forall₂ _ [] _ at h
    cases h
    rfl
  | cons b f ih =>
    cases b with
    | reduction | scaling => exact ih h
    | first a d =>
      change List.Forall₂ _ (.first a :: control (forget f)) _ at h
      cases h with
      | cons t u =>
        obtain ⟨e,r,v⟩ := t d
        refine congrArg₂ List.cons ?_ (ih u)
        exact mk_eq r e v
    | next a d =>
      change List.Forall₂ _ (.next a :: control (forget f)) _ at h
      cases h with
      | cons t u =>
        obtain ⟨e,r,v⟩ := t d
        refine congrArg₂ List.cons ?_ (ih u)
        exact mk_eq r e v

end
end FastLDMI.Audit.Price
