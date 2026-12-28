import GMP.Structures.Mutations

/-!
# Exact search results with a scalar witness
-/

namespace GMP.Structures.Mutations

variable {A B : Type}

structure Located (p : A → Prop) (u : Maybe A) : Prop where
  sound : u.1 = true → p u.2
  complete : ∀ a, p a → u.1 = true

namespace Located

variable {p q : A → Prop} {u v : Maybe A}

theorem congr (a : Located p u) (eq : ∀ x, p x ↔ q x) : Located q u :=
  ⟨fun t => (eq _).mp (a.sound t),fun x hx => a.complete x ((eq _).mpr hx)⟩

theorem image {f : A → B} (a : Located p u) :
    Located (fun y => ∃ x, p x ∧ f x = y) (u.1,f u.2) := by
  refine ⟨fun e => ⟨_,a.sound e,rfl⟩,?_⟩
  rintro y ⟨x,hx,_⟩
  exact a.complete _ hx

theorem combine (a : Located p u) (b : Located q v) :
    Located (fun x => p x ∨ q x) (if u.1 then u else v) := by
  split
  · next h => exact ⟨fun _ => .inl (a.sound h),fun _ _ => h⟩
  · next h =>
    exact ⟨fun e => .inr (b.sound e),fun x t =>
      b.complete x (t.resolve_left fun l => h (a.complete x l))⟩

theorem missed (a : Located p u) (e : u.1 = false) : ∀ x, ¬p x := by
  intro x hx
  have := a.complete x hx
  simp [e] at this

end Located
end GMP.Structures.Mutations
