import GMP.Direct.Report
import GMP.Direct.Support

/-! # From a one-based witness to a verified two-column reply -/

namespace GMP.Direct

open GMP.Search GMP.Search.Ordered.Input UMP.HI
open GMP.Panels GMP.Cost GMP.Reduction.ArrayCode GMP.Outer GMP.Queries
open GMP.Shell.Meta GMP.Panels.FrozenChart

variable {n m k c d j d₀ a₀ : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {L : Trail.Library} {U : Plugs.Store}
  {W V X Y Z : Type} {prep : Shelf.ReadWords W} {ask : Shelf.Get W} {w : W}
  {v : Tour.History.Data} {cmd : Kernel.Params}
  {mode : Shelf.Mode} {D : Dispatch.Service V} {A : Room.Contact W V}

attribute [local irreducible] FrozenChart.pack
open GMP.Panels.Dispatch (Keys Request Reply lookup keys)
open GMP.Queries.Posts (Reads Permitted)
variable {B : h.Bag} {u : Front (Row n m)} {r y i : Row n m}
  {sel : ℕ} {ban : Classes.Ban} {z : V} {p : ℕ}

open GMP.Near.Fixed
variable {e f : h.Badge} {u₁ u₂ : Plugs.Units} {q : Delta.Room W} {row : Row n m}
variable {C : Colors.Catalog D.directory (numRows n m)} {st : Fields V} {find : Finder V}

theorem Fields.emit_spec {K : Keys} {j : ℕ} {a b : Bit} {t : ℕ}
    {x y w : Axis.Face}
    (form : faces (st.record z,K,j) = (x,y,w))
    (left : Reads st.entry z (x,w) a c) (right : Reads st.entry z (y,w) b c)
    (tag : Reads st.color z w.1 t d) :
    Reads st.report z (K,j) (true,w.1,t,a,b) (reporting c d) := by
  have v := facesCode.bounded.choose_spec (st.record z,K,j)
  simp only [Reads,Fields.report,Fields.emit,Fields.unpack,Cost.bind,facesCode.value,form,
    frame,left.1,right.1,tag.1,ret]
  refine ⟨True.intro,?_⟩
  have := left.2
  have := right.2
  have := tag.2
  unfold reporting
  omega

theorem Fields.report_spec
    (lib : Trail.Valid h L) (stored : Plugs.Materialized (k,L,h.pack.1.1) U)
    (entries : Entries B st.entry z c) (record : st.record z = (h.pack.1.1,U))
    (tint : ∀ i, Reads st.color z i.val (u.tint i).val d)
    (msg : B.Inquiry true u r y sel ban) (hit : Hit B u r y sel ban i) :
    Reads st.report z (keys (B.view true).virtual r y,i.val)
      ((lookup (B.view true).virtual u r y).report i) (reporting c d) := by
  have lvl := msg.next_level hit.2
  have low := B.kept_at msg.refines hit.1.1
  have left := entries.virtual lib stored msg.first low lvl
  have right := entries.virtual lib stored msg.second low (msg.same.symm.trans lvl)
  apply Fields.emit_spec (st:=st) (K:=keys (B.view true).virtual r y) (j:=i.val) _ left right (tint i)
  rw [record]
  rfl

structure Access (B : h.Bag) (st : Fields V) (u : Front (Row n m)) (z : V)
    (c d : ℕ) : Prop where
  visible : (B.view true).initial.Refines u
  ledger : ∃ (W : Type) (ask : Shelf.Get W) (p : ℕ) (q : Delta.Room W),
    Delta.State B true ask p q ∧ st.sheet z = Console.sheet q
  record : ∃ L U, Trail.Valid h L ∧ Plugs.Materialized (k,L,h.pack.1.1) U ∧
    st.record z = (h.pack.1.1,U)
  tint : ∀ i : Row n m, Reads st.color z i.val (u.tint i).val d
  entries : Entries B st.entry z c

theorem verified (choice : D.classify = st.select)
    (service : D.directory.seek = seek find st.report)
    (access : ∀ u z, C.valid u z → Access B st u z c d) (lev : C.level = h.rank)
    (classPay : classCost ≤ C.price) (pay : p + reporting c d + 5 ≤ C.price)
    (matchRow : ∀ u r y sel ban, Admissible B u r y sel ban → ∀ z, C.valid u z →
      let v := find.run (z,B.inquiry true r y sel ban)
      C.valid u v.1.1 ∧ Found (Hit B u r y sel ban) v.1.2 ∧
        v.2 + C.credit u v.1.1 ≤ C.credit u z + p) :
    Dispatch.Supports D (B.view true).virtual C := by
  apply Exact.supports
  refine ⟨lev,fun u z ok => (access u z ok).visible,?_,?_⟩
  · intro u r y sel ban msg z ok
    refine answered service (matchRow _ _ _ _ _ msg _ ok) ?_ pay
    intro w good i hit
    have ready := access _ _ good
    obtain ⟨L,U,lib,stored,record⟩ := ready.record
    exact Fields.report_spec lib stored ready.entries record ready.tint msg.1 hit
  intro u z ok r y l s same pos
  obtain ⟨_,_,_,_,state,sheet⟩ := (access _ _ ok).ledger
  have hit := st.select_spec state sheet l s same pos
  rw [choice]
  exact ⟨hit.1,hit.2.trans classPay⟩

end GMP.Direct
