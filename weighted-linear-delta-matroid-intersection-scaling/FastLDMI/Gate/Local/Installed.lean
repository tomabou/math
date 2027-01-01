import FastLDMI.Gate.Local.Fetch

/-! # Stored table domains supplied by the builders -/
open Matrix Finset LDMI
namespace FastLDMI.Gate.Local
open Arms TJ TJ.Loom Audit.Calls
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {a b n c j : ℕ} {q m : V → V} {B : Matrix V V K} {s D : Finset V}
  {N : List (Block V K)} {P : List (TF.Band (Fin a) V K)}
  {v : Fin a → V → K} {t : Fin a → Finset V}

theorem entries (h : Links q B s D m c v t j N P) :
    ∀ e ∈ flat N, Readable e.api := by
  induction h with
  | nil => intro e g; cases g
  | @cons l N P X o b G pos a _ _ _ ih =>
    intro e u
    change e ∈ ⟨o.pivot,o.api⟩ :: flat N at u
    rcases List.mem_cons.mp u with rfl|g
    · exact readable a.unique a.good
    exact ih _ g

variable [DecidableEq K]

/-- Any mask is permitted, including a mask of a different size. -/
theorem cove_any (h : Links q B s D m c v t j N P) (S : Finset (Fin b)) :
    Linked (Cove.collect (flat N)) S 0 pass (Cove.list (flat N) S) :=
  cove_list (entries h) S

theorem cove_installed {o : Many.Extended.Reply V K} {F : TF.Book V K n}
    {src : Fin n → V} (h : Many.Good o.toAnswer F src c a b) (p : V) (i : Fin n) :
    Linked (Cove.fetch o) i.val 0 pass (Cove.leaf p o i) := by
  refine cove_leaf p h.det ?_ i (by rw [h.size]; exact i.isLt)
  intro j u
  rw [h.size] at u
  obtain ⟨l,⟨t,e,_⟩,_⟩ := h.fetch ⟨j,u⟩
  exact ⟨_,_,e⟩

theorem brook_installed {o : Extended.Reply V K} {F : TF.Book V K n}
    (h : TF.Good o.api F c) (u : TF.Unique o.api) (d : Axis V) (i : Fin n) :
    Linked (Brook.graph o) i.val 4 (follow (Cove.lists d)) (Brook.support d o i ()) :=
  brook_support d (readable u h) i (by rw [h.size]; exact i.isLt)

end
end FastLDMI.Gate.Local
