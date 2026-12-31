import Rank2.OnlineBatch.Initialize

/-! Give the address instance itself the measured size. Using the
standard instance with a syntactic set cardinality in its argument
could trigger an extra length pass even with a measured listing. -/
set_option autoImplicit false
namespace Rank2.Online
variable {n : ℕ}

@[instance_reducible, macro_inline] def keyed (z : ℕ) (h : z=n) : Address (Fin n) :=
  h ▸ Address.instFin z

@[instance_reducible, macro_inline] def keyedList (z : ℕ) (h : z=n) :
    @Listing (Fin n) (keyed z h) := by
  subst n; exact Listing.fin z

theorem keyed_eq (z : ℕ) (h : z=n) : keyed z h = Address.instFin n := by subst n;rfl

theorem keyed_fee (z : ℕ) (h : z=n) :
    @Listing.fee _ (keyed z h) (keyedList z h)=1 := by subst n;rfl

end Rank2.Online
