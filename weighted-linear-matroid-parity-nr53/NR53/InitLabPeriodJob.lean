import NR53.InitLabPeriodLayout
import NR53.PageTransfer
import NR53.GrebeBook
import NR53.BookPromote

/-! The physical vector tests use the active price class and the saved pivot coefficient. The initial sign is opposite to the pivot. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Finset Front Phys Skew Skew.Hubs Wedge
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n D d e u r m N t k a b l : ℕ} {x y : Cabinet F} {h g z : Pile F}
  {i j : Fin n}
open Matrix Bands
open scoped Classical
variable {p s : Fin n → ℤ} {L : Set (Fin n)} {γ : Fin n → Bool}
  {b : Fin n}
open Phys.Bands.Level Tables
variable {C : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n} {H : ℕ}
open Wedge.Recover Phys.Reader
variable {B : Plate F n} {P : FamilyOut F (Fin n)}
  {u : Fin n → Pile F} {G U : Type} {D₀ : Family F (Fin n) U}
  {R : Hubs D₀ G} {S : Set G} {ρ z₀ : Fin n → F} {w v : ℤ}
variable {π : Fin n → ℤ} {a : Partition n}
  {A : Tagged F (Fin n) (Fin (m+n))} {Q : Fin n → Tagged F (Fin n) (Fin (m+n))}
variable {t₁ : Palette n m}
open Recovery Recovery.Groups
variable {o : Mem Packing.Info} {val : Mem ℤ} {l₀ : Mem Pointer} {g₀ : Grid F}

section
variable {x : LayoutIn F}
namespace Displayed
variable (q : Displayed x a γ p u j L) (c : OpenCard B a γ s p u j L t P)

include q

theorem info (i : Fin n) : x.info i.val =
    ((a.pin i).val,x.2.1.2.1 i.val,γ i) := by
  rw [LayoutIn.info,tab_in _ _ (i.isLt.trans_eq q.dim.symm),LayoutIn.route,q.owner,q.color]

theorem bit : x.bit = !γ j := by
  rw [LayoutIn.bit,q.pivot,q.color]

include c

theorem price_at (i) (v : i ∈ L) : x.price i.val = B.price i := by
  simp only [LayoutIn.price,q.pivot,← (q.saved i v).len,c.len i v,q.price i v,c.price i v,
    stretch,Fin.val_inj]
  split <;> ring

theorem row (i) (v : i ∈ L) : x.row i.val = Partition.ray B j L i := by
  rw [LayoutIn.row,q.pivot,q.price_at c _ c.held,q.price_at c _ v,LayoutIn.get,
    ← (q.saved i v).last (c.points.exists_at _ v),c.points.coeff _ v]
  simp [Partition.ray,Spin.atPrice,vector,v,Fin.val_inj,Skew.axis,Pi.single_apply]

theorem contact
    (z : ∀ i, s i = Packing.sign (γ i)) :
    Packing.Contact (Packing.layout n n x.info)
      ((a.hubs B L).inputRow (Partition.ray B j L)) (a.active L) x.value x.bit := by
  rw [q.bit]
  apply c.contact z (fun i => by rw [q.info])
  · intro i e
    rw [LayoutIn.value,q.dim,ite_eq_left rfl,q.row c i e]
  · intro i e
    rw [LayoutIn.value,q.dim,ite_eq_right i.isLt.ne,ite_eq_left rfl,q.row c i e,zero_sub]
  intro i v k w
  rw [LayoutIn.value,q.dim,ite_eq_right i.isLt.ne,ite_eq_right k.isLt.ne,q.price_at c i v,
    q.price_at c k w,LayoutIn.get,← (q.saved i v).last (c.points.exists_at i v),
    c.points.entry i v k w]
  simp only [Partition.family,tightMatrix,of_apply,wall_at v w]

end Displayed
end

/-! The live rows, signs, prices and fixed selectors of the generated page have the exact types required by the shortest search. -/
section
open Recovery.Book
variable {r₀ : Recovery.Book.Argument F} {x : LayoutIn F}
namespace Displayed

theorem move_prices {x : Recovery.Deck} (d : Typed x R S p s)
    (e : ∀ i, R.ofAxis i ∈ S → p i = π i) : Typed x R S π s := by
  refine ⟨d.size,d.gate,d.openAt,d.owns,fun i h => (d.price i h).trans (e i h),d.bit,?_⟩
  intro i k
  have y := ((d.openAt i).mp k).1
  rw [d.skip _ k,e i y,e _ (show R.ofAxis (R.hub (R.ofAxis i)) ∈ S by rw [R.own];exact y)]

variable (q : Displayed x a γ p u j L) (c : OpenCard B a γ s p u j L t P)
include q c

theorem live :
    Packing.Ready (Packing.layout n n x.info) (a.hubs B L) (a.active L) :=
  c.ready (fun _ => by rw [q.info])
    (fun i => by rw [q.info];exact q.active i) (fun _ => by rw [q.info])

theorem typed (z : ∀ i, s i = Packing.sign (γ i)) (d : Recovery.Book.page r₀ = x.page) :
    Typed (Recovery.Book.sheet r₀) (a.hubs B L) (a.active L) B.price s := by
  rw [Recovery.Book.sheet,d,LayoutIn.page,LayoutIn.board,q.dim]
  refine move_prices (p:=fun i => x.grades i.val)
    ((Packing.layout n n x.info).cards.typed (q.live c) (fun _ => rfl) ?_) ?_
  · intro (i : Fin n)
    exact (z i).trans (congrArg (fun a : Packing.Info => Packing.sign a.2.2) (q.info i)).symm
  intro i y
  rw [LayoutIn.grades,tab_in _ _ (i.isLt.trans_eq q.dim.symm)]
  exact q.price_at c _ ((c.live_iff i).mp y)

theorem parts (z : ∀ i, s i = Packing.sign (γ i)) (d : Recovery.Book.page r₀ = x.page) :
    Packing.HasParts ((a.hubs B L).inputRow (Partition.ray B j L)) (a.active L) (Recovery.Book.page r₀) := by
  rw [d,LayoutIn.page,LayoutIn.board,q.dim]
  have b := q.live c
  have f : Packing.Ready (Packing.layout n n x.info)
      ((a.hubs B L).inputRow (Partition.ray B j L)) (a.active L) :=
    ⟨b.index,b.owner,b.live,b.small,b.tip⟩
  exact ⟨_,_,_,f.parts (v:=x.grades) (l:=x.2.2.2) (t:=x.pivot) (q.contact c z)⟩

end Displayed
end

/-! Every admitted physical inquiry yields the actual shortest two-terminal answer, the parent tagged response and the distributed support estimate. -/
section
open Recovery.Book Recovery.Labels Substitute Substitute.Pool Force
variable {x : LayoutIn F} {r₀ : Recovery.Book.Argument F}
open Recovery.Pins

structure Processed (r₀ : Recovery.Book.Argument F) (a : Partition n)
    (B : Plate F n) (j : Fin n) (L : Set (Fin n)) (s : Fin n → ℤ)
    (Q : Fin n → Tagged F (Fin n) (Fin m)) (T : Finset a.Free) : Prop where
  localSet : Wedge.confined (a.hubs B L) (a.active L) T
  hit : ((a.hubs B L).inputRow (Partition.ray B j L)).success (atN n r₀.2) T
  necessary : Indispensable ((a.hubs B L).inputRow (Partition.ray B j L)) (atN n r₀.2) T
  slots : ∀ i, (shortPage r₀).used (idAt i) = true ↔
    i ∈ actual (Set.range ((a.hubs B L).port T))
  dimension : (shortPage r₀).n true = T.card+1
  distribution : Distributes (shortPage r₀)
    (targets (a.hubs B L) T B.price s (fun k => Q k.val)) (tips (a.hubs B L) T)
    (Recovery.Book.heavy r₀).data m T.card
  job : Pins.Job (shortPage r₀)
    (targets (a.hubs B L) T B.price s (fun k => Q k.val)) (tips (a.hubs B L) T)
    (Recovery.Book.heavy r₀).data m j.val (responseTo (a.session B j L Q) j r₀.2)

theorem Displayed.process {ids : Keys n k} {Q : Fin n → Tagged F (Fin n) (Fin k)}
    (q : Displayed x a γ p u j L) (c : OpenCard B a γ s p u j L t P)
    (z : ∀ i, s i = Packing.sign (γ i))
    (children : ∀ k ∈ centers B.pin L, ids.Holds (B.cell k) (Q k))
    (d : Recovery.Book.page r₀ = x.page) (m : count r₀ = k)
    (h : Recover.Query p s j L w v (atN n r₀.2)) :
    ∃ T, Processed r₀ a B j L s Q T := by
  have e : Recovery.Book.size r₀ = n := by
    rw [Recovery.Book.size,d]
    exact q.dim
  subst n k
  obtain ⟨w',u⟩ := c.query h
  obtain ⟨d₀,f,ι,b⟩ := Packing.transfer (a:=r₀) (q.parts c z d)
  have y := Keys.here c.split children
  obtain ⟨T,r,g,o,b₀,b₁,g₁,j₀⟩ := set_job (pin:=j)
    (v:=vector j B L) (A:=wall B L) (Q:=fun k : a.Tops => Q k.val)
    b (q.typed c z d) (c.search h) u
    (cost:=ids.fee) (fun i h => (y _ h).priced) (ids.disjoint a L)
    (fun i h => (y _ h).unit) (fun i h => (y _ h).blank)
  exact ⟨T,r,g,o,b₀,b₁,g₁,j₀⟩

end

end NR53.Branched.Rescan.Period
