import NR15.Tier.VaRead
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Deal.Mini
open NR53 NR53.Phys NR53.Front NR53.PartialMove NR53.Phys.Bands
open NR15.Tier.Fold NR15.Run Finset Matrix Classical
open NR15.Tier.Market (plant plant_at pay_plant)
variable {F : Type} [Field F] [DecidableEq F]
  {x : Hand F} {n : ℕ} {X : Cabinet F} {ρ : Fin n → Fin n} {j : Fin n}
  {f : Axis x ↪ Fin n} {K : Grid F} {p : Level.Sound n X} {a : Site x X ρ j f}
  {m s t : ℕ} {q : Fold.Slot X}


abbrev Samples (F : Type) := Mem ℕ × Mem ℕ × Grid F
def samples (x : Hand F) (u : Offer F) : Samples F :=
  (back x,invert (ticks x u.2.1),generate x u)

def done (s : Samples F) (i k : ℕ) := s.2.2 (s.1 i) (s.1 k)
def fromR (x : Hand F) (u : Offer F) (s : Samples F) (q k : ℕ) :=
  s.2.2 (Deal.rows x + s.2.1 (u.2.2.1 q)) (s.1 k)
def fromC (x : Hand F) (u : Offer F) (s : Samples F) (q i : ℕ) :=
  s.2.2 (s.1 i) (2*Deal.pairs x + s.2.1 (u.2.2.1 q))

variable {i k : Fin n}

theorem done_eq (a : Site x X ρ j f) (p : Level.Sound n X) (K : Grid F)
    (u : currentPin n X i = j) (v : currentPin n X k = j)
    (e : Wave.ink X i) (g : ¬Wave.ink X k) :
    done (samples x (offer X K)) i.val k.val = Wave.resultGrid X K i.val k.val := by
  rw [Wave.end_val p K e]
  exact read a p K u v e g le_rfl (zeroR a K u e).1 (back_bound a _ _)
    (zeroR a K u e).2 (zeroC a K v) ((min_self _).trans (localEnd a).symm)

theorem fromR_eq (a : Site x X ρ j f) (K : Grid F)
    (h : tracked p j q) (v : currentPin n X k = j)
    (e : Wave.ink X (hub p q)) (g : ¬Wave.ink X k) :
    fromR x (offer X K) (samples x (offer X K)) q.val k.val =
    Wave.resultGrid X K (Level.count X+q.val) k.val := by
  rw [Wave.row_val p K q]
  obtain ⟨b,_,w⟩ := stamp a h
  change generate x (offer X K) (Deal.rows x + invert (ticks x (Wave.queue X))
    (Wave.priority (Level.directory X) q.val)) (back x k.val) = _
  rw [Wave.at_time,w]
  have r : Deal.rows x + localTime x X (Wave.time q) < smallRows x (clock x X) :=
    (Nat.add_lt_add_left b _).trans_le (Nat.le_succ _)
  exact read a p K h v e g (Wave.time_bound q).le r (back_bound a _ _)
    (before a K h _) (zeroC a K v) (min_eq_left b.le)

theorem fromC_eq (a : Site x X ρ j f) (K : Grid F)
    (h : tracked p j q) (u : currentPin n X i = j)
    (e : Wave.ink X i) (g : ¬Wave.ink X (hub p q)) :
    fromC x (offer X K) (samples x (offer X K)) q.val i.val =
    Wave.resultGrid X K i.val (Level.width X+q.val) := by
  rw [Wave.col_val p K e q]
  obtain ⟨b,_,w⟩ := stamp a h
  change generate x (offer X K) (back x i.val) (2*pairs x + invert (ticks x (Wave.queue X))
    (Wave.priority (Level.directory X) q.val)) = _
  rw [Wave.at_time,w]
  have c : 2*pairs x + localTime x X (Wave.time q) < smallCols x (clock x X) :=
    Nat.add_lt_add_left (b.trans_le ((Nat.le_add_left ..).trans (Nat.le_succ _))) _
  exact read a p K u h e g (Wave.time_bound q).le (zeroR a K u e).1 c
    (zeroR a K u e).2 (before a K h _) (min_eq_right b.le)

end NR15.Tier.Deal.Mini
