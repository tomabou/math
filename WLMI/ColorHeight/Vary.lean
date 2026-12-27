import WLMI.ColorHeight.Variation

/-! # Preserving the operand certificate under actual slot substitution -/
noncomputable section
namespace WLMI.ColorHeight
open History Twin WeightBits BodyHeight Design
open scoped Classical
variable {N k m : ℕ} {X Y : Ty} {x y : V}
  {a : Design.Name} {ι : Design.Name → Fin k} {κ : Design.Name → Fin m}

theorem raw_table (h : 0 < N) (ι : Design.Name → Fin k) (e : Expr (X ⊗ₜ .nat) Y) :
    raw h ι (.table e) = .table N (.seq (vectorTree X N k) (raw h ι e)) := rfl

theorem raw_read (h : 0 < N) (ι : Design.Name → Fin k)
    (e : Expr X (.tab Y)) (j : Expr X .nat) :
    raw h ι (.read e j) = .seq (.pair (raw h ι e)
      (.seq (raw h ι j) (tree (addrCode (K:=ℚ) h).program))) (.atom (.read N)) := rfl

theorem varies_local {d t : ℕ} (h : 0 < N) (X : Ty) (p : Weave.ScalarFamily d t)
    (hx : Update a ι κ x y) :
    Sim (observe (raw h ι ((Expr.localGate (X:=X) p).vary a)) x)
      (observe (raw h κ (.localGate (X:=X) p)) y) := by
  let H (k : ℕ) (X : Ty) := tree (headIn (K:=ℚ) (k:=k) (n:=d) (A:=X.val ℚ N) h).program
  let P := tree (p.impl (Twin.world ℚ)).program
  change Sim (observe (.seq (H k (.nat ⊗ₜ X)) P) x) (observe (.seq (H m X) P) y)
  apply Sim.follow
  apply Sim.table
  intro i
  apply Sim.follow
  apply Sim.pair
  · apply Sim.plain
    · repeat' first | constructor | (intro he; cases he)
    exact hx.seed
  · apply Sim.follow
    apply Sim.plain
    · repeat' first | constructor | (intro he; cases he)
    rfl

theorem varies (h : 0 < N) (e : Expr X Y) (hx : Update a ι κ x y) :
    Sim (observe (raw h ι (e.vary a)) x) (observe (raw h κ e) y) := by
  induction e generalizing x y with
  | atom o => exact varies_atom h o hx
  | localGate p => exact varies_local h _ p hx
  | slot u => exact varies_slot h _ u hx
  | size =>
    apply Sim.plain
    · repeat' first | constructor | (intro he; cases he)
    rfl
  | alphabet =>
    apply Sim.plain
    · repeat' first | constructor | (intro he; cases he)
    exact hx.seed
  | pair _ _ hp hq =>
    rw [Expr.vary,raw_pair,raw_pair]
    exact (hp hx).pair (hq hx)
  | ite _ _ _ hc hp hq =>
    rw [Expr.vary,raw_ite,raw_ite]
    exact (hc hx).branch (hp hx) (hq hx)
  | read _ _ hp hj =>
    rw [Expr.vary,raw_read,raw_read]
    exact ((hp hx).pair ((hj hx).follow _)).follow _
  | @seq X Y Z p q hp hq =>
    rw [Expr.vary,raw_seq,raw_seq,raw_pair]
    constructor
    · rw [observe,observe,result_bind,result_bind]
      apply Sim.result
      apply hq
      change Update _ _ _ (out _ _) (out _ _)
      rw [out_pair,out_pair,out_pair,out_atom,out_atom]
      exact hx.chain _ _ (hp hx).result
    · intro b hb
      rw [observe,check_bind] at hb ⊢
      constructor
      · intro e he
        change e ∈ ev _ _ at he
        rw [ev_pair,ev_pair] at he
        rcases List.mem_append.mp he with h|h
        · exact (Safe.atom (o:=.fst) (b:=b) (by constructor <;> intro he <;> cases he)) _ _ h
        rcases List.mem_append.mp h with h|h
        · have g : Safe b (raw ‹0 < N› ι (Expr.atom (X:=.nat ⊗ₜ X) .fst)) := by color_plain
          exact g _ _ h
        apply (hp hx).guard b _ e h
        intro v hv
        apply hb.1 v
        exact (show v ∈ ev _ _ by rw [ev_pair]; exact List.mem_append_right _ hv)
      · apply Sim.guard _ b hb.2
        apply hq
        change Update _ _ _ (out _ _) (out _ _)
        rw [out_pair,out_pair,out_pair,out_atom,out_atom]
        exact hx.chain _ _ (hp hx).result
  | @table X Y p hp =>
    change Sim (observe (raw h ι (.table (.seq (twist X .nat) (p.vary a)))) x) _
    rw [raw_table,raw_table]
    apply Sim.table
    intro i
    apply Sim.pre (by repeat' first | constructor | (intro he; cases he))
    apply Sim.right
    rw [vector_out,vector_out,raw_seq]
    apply Sim.pre (by repeat' first | constructor | (intro he; cases he))
    rw [twist_out]
    exact hp (hx.pass _)
  | @loop X Y p q hp hq =>
    change Sim (observe (raw h ι (.loop (p.vary a) (.seq (twist X (.nat ⊗ₜ Y)) (q.vary a)))) x) _
    rw [raw_loop,raw_loop]
    apply (hp hx).fold
    intro i z
    apply Sim.pre (by repeat' first | constructor | (intro he; cases he))
    apply Sim.right
    rw [cycle_out,cycle_out,raw_seq]
    apply Sim.pre (by repeat' first | constructor | (intro he; cases he))
    rw [twist_out]
    exact hq (hx.pass _)

theorem Certified.vary {e : Expr X Y} (he : Certified e) (a : Design.Name) :
    Certified (e.vary a) := by
  intro N k h ι x
  obtain ⟨κ,y,hx⟩ := can_update a ι x
  exact (varies h e hx).guard _ (he h κ y)

end WLMI.ColorHeight
