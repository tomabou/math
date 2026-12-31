import Rank2.OnlineBatch.Sets

/-! A computed intersection is also retained as a type of column
addresses. Its membership certificate is valid even for an arbitrary
ambient store, since only the two explicitly constructed masks are read. -/
set_option autoImplicit false
namespace Rank2.Online
open Large PutMask Listing
variable {A B : Wire} {E K I : Type} [Field K] [DecidableEq K] {c a : ℕ}

@[macro_inline] def EF.certify {p : Flow A B I} {P : I → Prop}
    (e : EF p c a)
    (hp : ∀ {K : Type} [Field K] [DecidableEq K] (h : K → ℕ) (x : Storage A K),
      P (e.run h x).val.1) : EF' p (Subtype.val (p:=P)) c a where
  run h x :=
    let r := e.run h x
    ⟨(⟨r.val.1,hp h x⟩,r.val.2),r.work,r.peak⟩
  ok := fun h _ _ hx => e.ok h hx
  same := fun h g x =>
    let s := congrArg Prod.snd (e.same h g x).1
    ⟨Prod.ext (Subtype.ext (congrArg Prod.fst (e.same h g x).1))
      s, (e.same h g x).2⟩

variable [Fintype E] [Address E] [Listing E] [DecidableEq E]

omit [Address E] [Listing E] in
theorem constant_writes (l : List E) (h : K → ℕ) (x : A K) :
    (writeAll l).run h x = (writeAll l).run h (A:=UnitW) () := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [writeAll,Code.run,ih]

@[noinline, nospecialize] def fixedSetup (S T : Finset E)
    (hc : fee E+3 ≤ c := by decide) :
    EC (PutMask.setup (W:=A) S T) c (2*fee E+7) where
  run h _ := (EC.setup (A:=UnitW) S T hc).run h ()
  ok := by
    intro K _ _ N h x y hy
    have hz : (PutMask.setup S T).run h y = (PutMask.setup (W:=UnitW) S T).run h () := by
      simp only [PutMask.setup,buildSet,Code.run,constant_writes _ h y]
    rw [hz]
    exact (EC.setup (A:=UnitW) S T hc).ok h (show Rep N UnitW () () from rfl)
  same := fun h g _ => (EC.setup (A:=UnitW) S T hc).same h g ()

@[noinline, nospecialize] def cut (S T : Finset E)
    (hc : fee E+4 ≤ c := by decide) :
    EF' (PutMask.intersect (W:=A) S T) (Subtype.val (p:=fun x => x=S ∩ T)) c (3*fee E+16) := by
  let write (V : Wire) := fixedSetup (A:=V) (c:=c) S T (by omega)
  let read := EF.collectSet (p:=PutMask.both (I:=E)) (c:=c)
    (fun i => EC.present i (by omega)) (by omega)
  refine EF.certify ((read.runOn (write A)).mono le_rfl (by omega)) ?_
  intro K _ _ h x
  exact ((read.runOn (write UnitW)).post
    (show Rep 0 UnitW () () from rfl) (intersect_ok S T h (W:=UnitW) ())).1

end Rank2.Online
