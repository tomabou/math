import FastLDMI.Audit.Peak.Address

/-!
# Keeping the paid lists at reset time

Recursion consumes the mask list for the trial. The final page uses
the source mask. Returned inventories are pointers to the outputs
of the very same calls to the descending scan.
-/
namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.PeakAudit
open LDMI Micro Arms.Dag Spool Control FastLDMI.Steps
noncomputable section

variable {n : ℕ} (width : ℕ) (old : Fin n → Option (ℕ × ℕ))
  (src : Finset (Fin n))

def train : List (Finset (Fin n)) → Evaluation (List (Inventory n))
  | [] =>
    let b := prepare src width old
    ⟨[b.value],[.branch,.jump] ++ b.events ++
      [.allocate,.store,.store,.jump]⟩
  | h::hs =>
    let b := prepare h width old
    let t := train hs
    ⟨b.value::t.value,[.branch,.load,.load,.load,.jump] ++
      b.events ++ [.jump] ++ t.events ++ [.allocate,.store,.store,.jump]⟩

theorem train_ok (hs : List (Finset (Fin n))) :
    (train width old src hs).value.map Inventory.items =
      (hs ++ [src]).map (entries (numericOrder n)) ∧
    ∀ t ∈ (train width old src hs).value, Stored width t := by
  have h (a : Finset (Fin n)) : (prepare a width old).value.items =
      entries (numericOrder n) a := (enumeration a width old).1
  induction hs with
  | nil =>
    simp only [train,List.map_cons,List.map_nil,List.nil_append,h,List.mem_singleton]
    exact ⟨trivial,by rintro _ rfl; exact (enumeration src width old).2.1⟩
  | cons a hs ih =>
    refine ⟨?_,?_⟩
    · simp only [train,List.map_cons,List.cons_append,h,ih.1]
    intro t v
    rcases List.mem_cons.mp v with g|g
    · subst t; exact (enumeration a width old).2.1
    exact ih.2 _ g

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.PeakAudit
