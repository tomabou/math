import WLMI.ColorHeight.Sim

/-! # Moving a slot to the extra argument of the expression -/
noncomputable section
namespace WLMI.ColorHeight
open History Twin WeightBits BodyHeight Design
open scoped Classical

variable {N k m : ℕ} {X Y : Ty} {x y : V}

structure Update (a : Design.Name) (ι : Design.Name → Fin k) (κ : Design.Name → Fin m)
    (x y : V) : Prop where
  seed : x.fst.snd = y.fst.snd
  args : x.snd.snd = y.snd
  slot : ∀ u, (if u = a then x.snd.fst else x.fst.fst.read (ι u).val) =
    y.fst.fst.read (κ u).val

theorem can_update (a : Design.Name) (ι : Design.Name → Fin k) (x : V) :
    ∃ (κ : Design.Name → Fin (k+1)) (y : V), Update a ι κ x y := by
  let f : Fin (k+1) → V := Fin.cons x.snd.fst (fun i : Fin k => x.fst.fst.read i.val)
  refine ⟨fun u => if u = a then 0 else (ι u).succ,
    .prod (.prod (.array f) x.fst.snd) x.snd.snd,rfl,rfl,?_⟩
  intro u
  by_cases h : u = a
  · subst u; simp [f,Value.fst,Value.read]
  · rw [ite_eq_right h,ite_eq_right h]
    symm
    change (Value.array f).read (ι u).succ.val = _
    rw [Value.read,dite_eq_left (ι u).succ.isLt]
    change f (ι u).succ = _
    exact Fin.cons_succ _ _ _

variable {a : Design.Name} {ι : Design.Name → Fin k} {κ : Design.Name → Fin m}

theorem Update.chain (h : Update a ι κ x y) (p q : V) (he : p = q) :
    Update a ι κ (.prod x.fst (.prod x.snd.fst p)) (.prod y.fst q) :=
  ⟨h.seed,he,h.slot⟩

theorem Update.pass (h : Update a ι κ x y) (z : V) :
    Update a ι κ (.prod x.fst (.prod x.snd.fst (.prod x.snd.snd z)))
      (.prod y.fst (.prod y.snd z)) :=
  h.chain _ _ (congrArg (fun v : V => Value.prod v z) h.args)

def twist (X Y : Ty) : Expr ((.nat ⊗ₜ X) ⊗ₜ Y) (.nat ⊗ₜ X ⊗ₜ Y) :=
  .pair (.seq (.atom .fst) (.atom .fst))
    (.pair (.seq (.atom .fst) (.atom .snd)) (.atom .snd))

def vectorTree (X : Ty) (N k : ℕ) : Twin.Tree :=
  tree (vectorIn (K:=ℚ) (N:=N) (A:=Hub ℚ N k) (X:=X.val ℚ N)).program

theorem vector_out (X : Ty) (N k : ℕ) (i : Fin N) (x : V) :
    out (vectorTree X N k) (.prod x (.nat i.val)) =
      .prod x.fst (.prod x.snd (.nat i.val)) := by
  change out (.pair (.seq (.atom .fst) (.atom .fst))
    (.pair (.seq (.atom .fst) (.atom .snd)) (.seq (.atom .snd) (.atom (.val N))))) _ = _
  rw [out_pair,out_pair]
  rfl

theorem cycle_out (X Y : Ty) (N k : ℕ) (i : Fin N) (x z : V) :
    out (cycleTree X Y N k) (.prod x (.prod (.nat i.val) z)) =
      .prod x.fst (.prod x.snd (.prod (.nat (N-1-i.val)) z)) := by
  change out (.pair (.seq (.atom .fst) (.atom .fst))
    (.pair (.seq (.atom .fst) (.atom .snd)) (.pair _ (.seq (.atom .snd) (.atom .snd))))) _ = _
  rw [out_pair,out_pair,out_pair]
  rfl

theorem twist_out (h : 0 < N) (ι : Design.Name → Fin k) (X Y : Ty) (x z : V) :
    out (.pair (.atom .fst) (raw h ι (twist X Y))) (.prod x.fst (.prod x.snd z)) =
      .prod x.fst (.prod x.snd.fst (.prod x.snd.snd z)) := by
  unfold twist
  rw [out_pair,raw_pair,out_pair,raw_pair,out_pair]
  rfl

theorem varies_atom (h : 0 < N) (o : Op X Y) (hx : Update a ι κ x y) :
    Sim (observe (raw h ι ((Expr.atom o).vary a)) x) (observe (raw h κ (.atom o)) y) := by
  rw [Expr.vary,raw_seq,raw_atom,raw_atom]
  apply Sim.pre
  · repeat' first | constructor | (intro he; cases he)
  apply Sim.follow
  apply Sim.plain
  · constructor <;> intro he <;> cases he
  rw [out_atom,out_pair,out_atom]
  exact hx.args

theorem varies_slot (h : 0 < N) (X : Ty) (u : Design.Name) (hx : Update a ι κ x y) :
    Sim (observe (raw h ι ((Expr.slot (X:=X) u).vary a)) x)
      (observe (raw h κ (.slot (X:=X) u)) y) := by
  rw [Expr.vary]
  have hs := hx.slot u
  split <;> rename_i g
  · rw [ite_eq_left g] at hs
    exact Sim.plain (by repeat' first | constructor | (intro he; cases he)) hs
  · rw [ite_eq_right g] at hs
    exact Sim.plain (by repeat' first | constructor | (intro he; cases he)) hs

end WLMI.ColorHeight
