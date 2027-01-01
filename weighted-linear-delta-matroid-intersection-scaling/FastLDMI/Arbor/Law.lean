import FastLDMI.Arbor.Surface

/-!
# Replacing the fee function away from legal inputs
-/
open Matrix Sum Finset LDMI
open scoped Matrix
namespace FastLDMI.Polar.Table
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {S T : Table V K} {J : Finset V} {h : V} {P : Rep V K}

structure SameLaw (S T : Table V K) : Prop where
  legal : ∀ J, S.legal J ↔ T.legal J
  fee : ∀ J, S.legal J → S.fee J = T.fee J
  price : S.q = T.q
  map : S.map = T.map

namespace SameLaw
variable (a : SameLaw S T)
include a

theorem cap (p : S.legal J) : S.cap J = T.cap J := by rw [Table.cap,Table.cap,a.fee J p,a.price]

theorem state (J : Finset V) : S.state J = T.state J := by rw [Table.state,Table.state,a.map]

theorem exact (p : S.legal J) : S.Exact J P ↔ T.Exact J P := by
  rw [Table.Exact,Table.Exact,a.cap p,a.price,a.state]

theorem offers : S.offers = T.offers := by
  ext P
  exact exists_congr fun J => (and_congr_right (fun u => a.exact (P := P) u)).trans (and_congr (a.legal J) Iff.rfl)

theorem safe (u : T.Safe) : S.Safe := by
  refine ⟨by rw [a.map]; exact u.iso,fun J p => ?_⟩
  rw [a.state,a.price,a.cap p]; exact u.bound J ((a.legal _).mp p)

theorem ordinary (u : T.Ordinary) : S.Ordinary := by
  refine ⟨a.safe u.toSafe,fun {J} p => ?_⟩
  rw [a.state]; exact u.even ((a.legal _).mp p)

theorem good (u : T.Good h) : S.Good h :=
  ⟨a.ordinary u.toOrdinary,by rw [a.offers]; exact u.full⟩

end SameLaw
end FastLDMI.Polar.Table
