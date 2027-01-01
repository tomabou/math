import FastLDMI.Arms.Track

/-! # Linking adjacent levels by unit entries -/
open Finset Sum LDMI
namespace FastLDMI.Arms.Track
variable {G L T K : Type}

def hub (x : L) : Axes T L := inr (inl x)
def endpt (x : L) : Axes T L := inr (inr x)

variable (a : Track G L) [Field K] (B : Mat (Axes T L) K)

/-- Before the links are installed the first endpoint of every
pair is the same physical hub throughout its group. -/
def Copies := ∀ x y, a.group x = a.group y → ∀ v, B (hub x) v = B (hub y) v

def high : Axes T L → Bool
  | inr (inl x) => decide (0 < a.level x)
  | _ => false

variable [DecidableEq G]

def arrow : Axes T L → Axes T L → K
  | inr (inl x),inr (inr y) => if a.follows x y then 1 else 0
  | _,_ => 0

def wire (u v : Axes T L) : K :=
  if a.high u then a.arrow u v else if a.high v then -a.arrow v u else B u v

variable {a B} {x y : L} {u v : Axes T L}

omit [DecidableEq G] in
@[simp] theorem high_hub : a.high (hub (T := T) x) ↔ 0 < a.level x := by
  simp [high,hub]

omit [DecidableEq G] in
@[simp] theorem high_end : a.high (endpt (T := T) x) = false := rfl

omit [DecidableEq G] in
@[simp] theorem high_term {i : T} : a.high (inl i) = false := rfl

@[simp] theorem arrow_hub (a : Track G L) (u : Axes T L) (x : L) :
    (a.arrow u (hub x) : K) = 0 := by
  rcases u with _|(_|_) <;> rfl

omit [DecidableEq G] in
theorem high_at (b : a.high v) : ∃ x : L, v = hub x ∧ 0 < a.level x := by
  rcases v with _|(_|_)
  · contradiction
  · exact ⟨_,rfl,high_hub.mp b⟩
  contradiction

theorem wire_alt (a : Track G L) (alt : Alt B) : Alt (a.wire B) := by
  constructor
  · intro i
    by_cases h : a.high i
    · obtain ⟨x,e,_⟩ := high_at h
      rw [wire,if_pos h,e,arrow_hub]
    rw [wire,if_neg h,if_neg h,alt.diag]
  intro i j
  by_cases x : a.high i
  · by_cases y : a.high j
    · obtain ⟨u,e,_⟩ := high_at x
      obtain ⟨v,f,_⟩ := high_at y
      rw [wire,wire,if_pos x,if_pos y,e,f,arrow_hub,arrow_hub,neg_zero]
    rw [wire,wire,if_pos x,if_neg y,if_pos x,neg_neg]
  by_cases y : a.high j
  · rw [wire,wire,if_neg x,if_pos y,if_pos y]
  rw [wire,wire,if_neg x,if_neg y,if_neg x,if_neg y,alt.skew]

theorem edge (h : a.follows x y) : Edge (a.wire B) (hub x) (endpt y) := by
  have t : 0 < a.level x := h.2 ▸ Nat.succ_pos _
  simp [Edge,wire,hub,endpt,high,arrow,t,h]

theorem edge_only (t : 0 < a.level x) (e : Edge (a.wire B) (hub x) v) :
    ∃ y, v = endpt y ∧ a.follows x y := by
  have nz : (a.arrow (hub x) v : K) ≠ 0 := by
    rwa [Edge,wire,if_pos (high_hub.mpr t)] at e
  rcases v with _|(_|y)
  · exact (nz rfl).elim
  · exact (nz rfl).elim
  refine ⟨y,rfl,?_⟩
  by_contra bad
  exact nz (if_neg bad)

theorem equal_rows (same : a.Copies B) (g : a.group x = a.group y) (l : a.level x = a.level y)
    (i : Axes T L) : a.wire B (hub x) i = a.wire B (hub y) i := by
  have e : (a.arrow (hub x) i : K) = a.arrow (hub y) i := by
    rcases i with _|(_|k) <;> simp [hub,arrow,follows,g,l]
  have b : a.high (hub (T := T) x) = a.high (hub (T := T) y) := by simp [hub,high,l]
  rw [wire,wire,e,b,arrow_hub,arrow_hub,same x y g i]

variable [Fintype T] [Fintype L] [DecidableEq T] [DecidableEq L]
    {t : Finset T} {d : Finset L}

theorem reg_prefix (alt : Alt B) (same : a.Copies B) (ok : Reg (a.wire B) (axes t d)) :
    a.Prefix d := by
  have w := a.wire_alt alt
  constructor
  · intro x hx y hy g l
    have eq : hub (T := T) x = hub y := Polar.no_repeat ok (FastLDMI.mem_first.mpr hx) (FastLDMI.mem_first.mpr hy)
      (fun i _ => by rw [w.skew, w.skew i (hub y),equal_rows same g l])
    exact Sum.inl.inj (Sum.inr.inj eq)
  intro x hx t
  obtain ⟨v,hv,e,_⟩ := ok.edge_minor w (FastLDMI.mem_first.mpr hx)
  obtain ⟨y,rfl,u⟩ := edge_only t e
  exact ⟨y,mem_second.mp (mem_erase.mp hv).2,u⟩

end FastLDMI.Arms.Track
