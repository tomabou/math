import NR53.ExtractUnits
import NR53.BookProgram

/-! Shared options are read from the ordinary masks at their option indices, pure pairs at their direct indices, and singletons precisely when consumed. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Recovery
open Matrix Finset Skew Skew.Fan Wedge Ordinary Force Rack
namespace Extract
variable {F U H : Type} [Field F] {N : ℕ}
  {D : Skew.Family F (Fin N) U} {R : Hubs D H} {S : Set H}
  {x : Loom F} {d : Fan (Fin N) (Fin x.a) (Fin x.h)}
  {a : ArrayFor d (Fin x.c) x.tray} {y : Answer}
  {ι : Fin x.c ⊕ Fin x.h → Fin N}
open Book
variable {b : Argument F}

structure Keys (b : Argument F) (a : ArrayFor d (Fin x.c) x.tray) : Prop where
  size : Book.size b = N
  options : ∀ j, selector b (d.pos j).val = (1,x.k+j.val)
  pure : ∀ j, selector b (pureAt a j).val = (1,x.k+x.a+j.1.val)
  units : ∀ j, selector b (singlesAt a j).val = (2,j.val.val)
  other : ∀ i : Fin N, (∀ j, d.pos j ≠ i) → (∀ j, a.free j ≠ i) → (selector b i.val).1 = 0

theorem left_at (i : Fin x.r) : i ∈ x.left y ↔ y.2 i.val = true := by
  change i ∈ univ.filter (fun j => y.2 j.val = true) ↔ _
  simp

theorem Keys.read (h : Keys b a) (i : Fin N) :
    (fill b y).used i.val = true ↔ i ∈ a.root (x.pureChoices y) (x.picked y) (x.left y) := by
  rw [use_fill (i.isLt.trans_eq h.size.symm),union]
  constructor
  · intro t
    by_cases g : ∃ j, d.pos j = i
    · obtain ⟨j,rfl⟩ := g
      refine .inr (.inr ⟨j,?_,rfl⟩)
      change y.1 (x.k+j.val) = true
      simpa [flag,h.options] using t
    by_cases u : ∃ j, a.free j = i
    · obtain ⟨j|j,rfl⟩ := u
      · refine .inr (.inl ⟨j,?_,rfl⟩)
        change flag y (selector b (pureAt a j).val) = true at t
        change y.1 (x.k+x.a+j.1.val) = true
        simpa [flag,h.pure] using t
      · change flag y (selector b (singlesAt a j).val) = true at t
        refine .inl (fixed_iff.mpr ⟨j,?_,rfl⟩)
        simpa [flag,h.units,left_at] using t
    simp [flag,h.other i (not_exists.mp g) (not_exists.mp u)] at t
  · rintro (v|⟨j,m,rfl⟩|⟨j,m,rfl⟩)
    · obtain ⟨j,m,rfl⟩ := fixed_iff.mp v
      simpa [flag,h.units,left_at] using m
    · simpa [flag,h.pure] using (show y.1 (x.k+x.a+j.1.val) = true from m)
    · simpa [flag,h.options] using (show y.1 (x.k+j.val) = true from m)

/-! The table already used by the ordinary solver also serves as the uncompressed physical contact matrix at the root. -/
section
open Groups
variable {π σ : Fin N → ℤ}
  {m : Format (Fin N) (Key (Fin x.a) (Fin x.h)) F D.B x.2.1}

structure Table (b : Argument F) (a : ArrayFor d (Fin x.c) x.tray)
    (m : Format (Fin N) (Key (Fin x.a) (Fin x.h)) F D.B x.2.1) : Prop extends Keys b a where
  data : (Book.input b).data = x.2.1
  side : ∀ i : Fin N, (sheet b).row i.val = m.row i
  address : ∀ i : Fin N, (sheet b).num i.val = m.idx i

theorem Keys.typed_at (h : Keys b a) (t : Typed (sheet b) R S π σ) :
    Typed (fill b y) R S π σ := by
  have s (i : Fin N) := data_fill (a:=b) (y:=y) (i.isLt.trans_eq h.size.symm)
  refine ⟨h.size.ge,fun j u _ => lt_of_lt_of_eq u h.size,?_,?_,?_,?_,?_⟩
  · intro i; rw [(s i).2.1];exact t.openAt i
  · intro i g; rw [(s i).2.2.1];exact t.owns i g
  · intro i g; rw [(s i).2.2.2.1];exact t.price i g
  · intro i g; rw [(s i).1];exact t.bit i g
  · intro i g; rw [(s i).2.2.2.2.1];rw [(s i).2.1] at g; exact t.skip i g

theorem Table.ready [Fintype U] (k : Table b a m) (h : Allocation R S a ι)
    (v : Loom.Offered a D.B y) :
    ∃ T, RootFit (fill b y) R S (fixed a y) T (Book.input b).data := by
  obtain ⟨T,t,r,e⟩ := h.offered v
  have u (i : Fin N) := data_fill (a:=b) (y:=y) (i.isLt.trans_eq k.size.symm)
  have w (i : Fin N) := (u i).1.trans (k.side i)
  have g (i : Fin N) := (u i).2.2.2.2.2.trans (k.address i)
  refine ⟨T,k.size,fun i q => h.excluded q,?_,r,t,?_,?_⟩
  · rw [e]; exact k.read
  · intro i j _ _;rw [w,w];exact m.same _ _
  · intro i j _ _;rw [w,w,g,g,k.data];exact m.cell _ _

end

end Extract

end NR53.Recovery
