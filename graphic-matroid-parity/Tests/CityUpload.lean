import Tests.CityPrefix
import GMP.Time.Search.CofferPush

/-!
# Register a terminal and immediately upload its new records

The search creates two empty arrays. The same arrays returned
by registration are the input to the calendar update. The twelve
additional operations are the ones in `Coffer.push_eq`.
-/

namespace GMP.Search.Coffer

open GMP.Cost GMP.Graphic Wire Wire.Locker
variable {X : Type} {lib : Desk.Library X} {E : District.Config} {B : District.Book}
  {V : Calendar.Clock X} {U : City.Signal} {hot : Bool}

theorem registered (w : Calendar.OK lib E B V) (r : Calendar.ReleaseAt E B V U hot)
    (h : City.Separated E.a B.Z) :
    ∃ Z A P i V' j,
      City.arrive (E.a.request U B.Z #[] #[]) = (E.a.scene Z.store A P,i) ∧
      Calendar.upload lib (Calendar.fill E hot V U A P) = (V'.data,j) ∧
      push lib (input E B V hot U) = (data E (B.push Z U A) V',i+j+12) ∧
      Installation lib E B (B.push Z U A) V V' hot U (i+j+12) ∧
      City.Entry E.a U B.Z #[] #[] Z A P ∧ City.Separated E.a Z ∧
      ∀ u, (B.push Z U A).U u → ∀ v, (B.push Z U A).U v →
        u.2.1 = true → v.2.1 = false →
        (City.Hits E.a u v ↔ ∃! z, City.Realizes E.a Z u v z) := by
  have start := w.book.names
  have date : City.Dated E.a B.Z U.time := r.fresh.when.symm ▸ w.book.date
  obtain ⟨Z,A,P,i,a,e,k,d,t⟩ :=
    City.Separated.insert_dual start.env r.fresh.legal start.stable h date #[] #[]
  obtain ⟨V',j,b,s⟩ := Calendar.upload_spec w r e
  refine ⟨Z,A,P,i,V',j,a,b,push_eq a b,⟨s.ok,s.day,s.cursor,?_,s.quiet,rfl,?_,pay d t s⟩,
    e,k,fun _ p _ q m n => s.ok.book.names.alternative k p q m n⟩
  · rw [s.marks,Chill.low]
  exact congrArg Nat.succ r.fresh.when

end GMP.Search.Coffer
