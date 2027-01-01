import FastLDMI.Audit.OverlaySteps.Loops

/-! The refresh command in HI.Code, including the false branch. -/
namespace FastLDMI.Audit.OverlaySteps
open HI HI.Code LDMI

/-- Three arrays indexed by the same vertex. This is one cell of
the directory, containing a stamp and two pointers. -/
structure Entry (U K : Type) where
  stamp : ℕ
  row : U → K
  col : U → K

/-- Unspecified initial contents of the newly allocated tables. -/
structure Uninit (U K : Type) where
  directory : U → Entry U K
  rows : U → U → K
  cols : U → U → K

variable {U K : Type} [DecidableEq U]

def directory (c : ℕ) (b : U → Entry U K) : Overlay U K :=
  ⟨c,fun i => (b i).stamp, fun i => (b i).row, fun i => (b i).col⟩

/-- Marked vertices run two scans, each on the entire axis. Unmarked
vertices copy only the old stamp and line pointers. The surrounding
loop includes the write publishing the record. -/
def prepare (d : Axis U) (P : Overlay U K) (c : ℕ) (m : U → Bool)
    (g : U → U → Log K) (h : Uninit U K) (i : U) : Log (Entry U K) :=
  if m i then
    let r := fill d (g i) (h.rows i)
    let k := fill d (fun j => g j i) (h.cols i)
    ⟨⟨c,r.value,k.value⟩,
      [.read,.branch,.read,.read,.call] ++ r.tape ++ [.read,.read,.call] ++ k.tape ++
        [.read,.write,.write,.write]⟩
  else
    ⟨⟨P.stamp i,P.row i,P.col i⟩,
      [.read,.branch,.read,.index,.read,.index,.read,.index,.read,.write,.write,.write]⟩

def update (d : Axis U) (P : Overlay U K) (m : U → Bool) (g : U → U → Log K)
    (h : Uninit U K) : Log (Overlay U K) :=
  let c := P.clock + 1
  let k := fill d (prepare d P c m g h) h.directory
  ⟨directory c k.value,[.read,.add,.write] ++ k.tape⟩

variable [Fintype U] {S : Finset U} {m : U → Bool}

theorem prepare_exact (d : Axis U) (P : Overlay U K) (c : ℕ)
    (b : ∀ i, m i = true ↔ i ∈ S)
    (g : U → U → Log K) (h : Uninit U K) (i : U) :
    (prepare d P c m g h i).value =
        (if i ∈ S then ⟨c,fun j => (g i j).value,fun j => (g j i).value⟩
          else ⟨P.stamp i,P.row i,P.col i⟩) ∧
    (prepare d P c m g h i).time = 12 + if i ∈ S then
       visit d.indices (fun j => (g i j).time) + visit d.indices (fun j => (g j i).time)
       else 0 := by
  by_cases e : i ∈ S
  · obtain ⟨v,t⟩ := fill_exact d (g i) (h.rows i)
    obtain ⟨w,u⟩ := fill_exact d (fun j => g j i) (h.cols i)
    simp only [prepare,b,e,if_true,v,w,true_and,Log.time,List.length_append,
      List.length_cons,List.length_nil] at *
    omega
  simp only [prepare,b,e,if_false]; exact ⟨trivial,rfl⟩

theorem update_exact (d : Axis U) (P : Overlay U K)
    (b : ∀ i, m i = true ↔ i ∈ S)
    (g : U → U → Log K) (h : Uninit U K) :
    (update d P m g h).value = P.push S (fun i j => (g i j).value) ∧
    (update d P m g h).time = refreshTime d.indices S (fun i j => (g i j).time) := by
  obtain ⟨v,t⟩ := fill_exact d (prepare d P (P.clock+1) m g h) h.directory
  constructor
  · simp only [update,v,directory,Overlay.push,(prepare_exact d P (P.clock+1) b g h _).1]
    congr 1 <;> funext i <;> split <;> rfl
  have w := funext fun i => (prepare_exact d P (P.clock+1) b g h i).2
  simp only [Log.time,update,List.length_append,List.length_cons,List.length_nil]
  change 3 + (fill d (prepare d P (P.clock+1) m g h) h.directory).time = _
  rw [t,w]; rfl

theorem updated {P : Overlay U K} {A : Mat U K} (p : P.Represents A) (d : Axis U)
    (b : ∀ i, m i = true ↔ i ∈ S)
    (g : U → U → Log K) (h : Uninit U K) :
    (update d P m g h).value.Represents (refresh A S (fun i j => (g i j).value)) ∧
    (update d P m g h).time = refreshTime d.indices S (fun i j => (g i j).time) := by
  obtain ⟨v,t⟩ := update_exact d P b g h
  rw [v]
  exact ⟨Overlay.correct p S _,t⟩

end FastLDMI.Audit.OverlaySteps
