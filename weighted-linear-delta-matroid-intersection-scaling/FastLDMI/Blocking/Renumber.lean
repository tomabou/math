import FastLDMI.Blocking.Rack

/-! Changing the order used for external coordinates changes neither
the tests nor the path witnesses. Only the two coordinate labels in
each input and output word are changed. -/
namespace FastLDMI.Blocking.Layers
open LDMI Finset
variable {U X Y K : Type} [Field K] {G : Records U K} {o : U}
    {rows : U → Word X K} {t : ℤ} {k : ℕ}


def renameWord (e : X ≃ Y) (v : Word X K) : Word Y K :=
  v.map fun p => ((e p.1.1,p.1.2),e p.2.1,p.2.2)

def renameEntry (e : X ≃ Y) (a : Entry U X K) : Entry U Y K :=
  (renameWord e a.1,a.2)

def renameShelf (e : X ≃ Y) (s : Shelf U X K) : Shelf U Y K :=
  (s.1,s.2.map (renameEntry e))

def renameRows (e : X ≃ Y) (v : U → Word X K) := fun i => renameWord e (v i)

omit [Field K] in
theorem rename_inverse (e : X ≃ Y) (v : U → Word X K) :
    renameRows e.symm (renameRows e v) = v := by
  funext i
  simp only [renameRows,renameWord]
  cases v i <;> simp

theorem simple_change (e : X ≃ Y) {v : Word X K} (h : Word.Simple v) :
    Word.Simple (renameWord e v) := by
  intro p t
  obtain ⟨_,a,rfl⟩ := Option.map_eq_some_iff.mp t
  exact h _ a

theorem compatible_change (e : X ≃ Y) {v w : Word X K} (h : Word.Compatible v w) :
    Word.Compatible (renameWord e v) (renameWord e w) := by
  rcases h with rfl|rfl|⟨a,b⟩
  · exact .inl rfl
  · exact .inr (.inl rfl)
  exact .inr (.inr ⟨simple_change e a,simple_change e b⟩)

variable [Fintype U] [DecidableEq U] [DecidableEq X] [DecidableEq Y]

omit [DecidableEq U] [Fintype U] in
theorem renamed (e : X ≃ Y) (v : Word X K) (i : X) :
    Word.decode (renameWord e v) (e i) = Word.decode v i := by
  cases v <;> simp [renameWord,Word.decode,basis]

omit [DecidableEq X] [DecidableEq Y] in
theorem FitPair.change (h : FitPair G o rows) (e : X ≃ Y) :
    FitPair G o (renameRows e rows) where
  ok a b c d := compatible_change e (h.ok a b c d)

theorem emit_at (e : X ≃ Y) (v : U → Word X K) (G : Records U K) (o : U)
    (Q : Finset U) (i : X) :
    G.emit (values (renameRows e v)) o Q (e i) = G.emit (values v) o Q i := by
  simp [Records.emit,mix,values,renameRows,renamed]

theorem Realized.change {a : Entry U X K} (u : Realized G o rows t a) (e : X ≃ Y) :
    Realized G o (renameRows e rows) t (renameEntry e a) := by
  obtain ⟨q,n,v⟩ := u.direction
  refine ⟨u.group,u.count,u.length,q,n,?_⟩
  intro y
  obtain ⟨i,rfl⟩ := e.surjective y
  rw [emit_at]
  exact (v i).trans (congrArg (q * ·) (renamed e a.1 i).symm)

variable [Fintype X] [Fintype Y] {L : List (Entry U X K)}
    {W : List (Shelf U X K)}

omit [DecidableEq U] [Fintype U] [DecidableEq X] [DecidableEq Y] in
theorem tests_change (e : X ≃ Y) (z : Y → K) {u : X → K} {v : Y → K}
    (f : ∀ i, v (e i) = u i) : test (z ∘ e) u = test z v := by
  unfold test
  refine Fintype.sum_equiv e _ _ ?_
  exact fun i => by simp [f]

theorem Detect.change (e : X ≃ Y) {z : Y → K} (w : Detect G o (renameRows e rows) t z) :
    Detect G o rows t (z ∘ e) := by
  obtain ⟨Q,a,b,k⟩ := w
  exact ⟨Q,a,b,by rw [tests_change e z (emit_at e rows G o Q)]; exact k⟩

theorem Output.change (v : Output G o rows t L) (e : X ≃ Y) :
    Output G o (renameRows e rows) t (L.map (renameEntry e)) where
  realized := by
    intro a h
    obtain ⟨x,m,rfl⟩ := List.mem_map.mp h
    exact (v.realized _ m).change e
  detects := by
    intro z b s
    apply v.detects _ (b.change e)
    intro a h
    rw [Word.vector,tests_change e z (renamed e a.1)]
    exact s _ (List.mem_map_of_mem h)
  used := by
    intro a h
    obtain ⟨x,m,rfl⟩ := List.mem_map.mp h
    obtain ⟨i,n⟩ := v.used _ m
    exact ⟨e i,by rw [Word.vector,renameEntry,renamed]; exact n⟩
  bound := by
    intro S h
    rw [List.length_map,← card_image_of_injective S e.symm.injective]
    apply v.bound
    intro i a x n
    rw [← renamed e]
    exact h i a _ (fun m => n (mem_image.mpr ⟨_,m,e.symm_apply_apply x⟩))

theorem Rack.change (r : Rack G o rows t k W) (e : X ≃ Y) :
    Rack G o (renameRows e rows) t k (W.map (renameShelf e)) := by
  induction r with
  | nil => exact .nil
  | add _ u ih => exact .add ih (u.change e)

theorem Rack.restore {J : List (Shelf U Y K)} (e : X ≃ Y)
    (r : Rack G o (renameRows e rows) t k J) :
    Rack G o rows t k (J.map (renameShelf e.symm)) :=
  by simpa only [rename_inverse] using r.change e.symm

omit [Field K] [DecidableEq U] [Fintype U] [DecidableEq X] [DecidableEq Y]
    [Fintype X] [Fintype Y] in
theorem supply_rename (e : X ≃ Y) (W : List (Shelf U X K)) :
    supply (W.map (renameShelf e)) = supply W := by
  simp [supply,Forest.tally,Function.comp_def,renameShelf]

end FastLDMI.Blocking.Layers
