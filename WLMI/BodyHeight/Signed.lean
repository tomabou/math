import WLMI.SetupHeight.Bounds

/-! # Signed integers on actual tapes, irrespective of other scalar operations -/
noncomputable section
namespace WLMI.BodyHeight
open History Twin WeightBits

variable {b c m n r : ℕ} {x y : V}

def Signed (b : ℕ) (x : V) : Prop :=
  ∀ ⦃z : ℤ⦄, Inside (.int z) x → z.natAbs ≤ 2^b

namespace Signed

theorem mono (h : Signed b x) (hb : b ≤ c) : Signed c x :=
  fun ⦃_⦄ hi => (h hi).trans (Nat.pow_le_pow_right (by decide) hb)

theorem prod (h : Signed b x) (g : Signed b y) : Signed b (.prod x y) := by
  intro z hz
  cases hz with
  | fst hi => exact h hi
  | snd hi => exact g hi

theorem fst (h : Signed b x) : Signed b x.fst := by
  cases x <;> simp only [Value.fst] <;> intro z hz <;> first | exact h (.fst hz) | cases hz

theorem snd (h : Signed b x) : Signed b x.snd := by
  cases x <;> simp only [Value.snd] <;> intro z hz <;> first | exact h (.snd hz) | cases hz

theorem integer (h : Signed b x) : x.integer.natAbs ≤ 2^b := by
  cases x <;> simp only [Value.integer] <;> first | exact Nat.zero_le _ | exact h .here

theorem items (h : Signed b x) : ∀ y ∈ x.items, Signed b y := by
  cases x <;> simp [Value.items]
  intro y hy z hz
  exact h (.stack hy hz)

theorem stack {xs : List V} (h : ∀ v ∈ xs, Signed b v) : Signed b (.stack xs) := by
  intro z hz
  cases hz with | stack hi hg => exact h _ hi hg

theorem array {f : Fin n → V} (h : ∀ i, Signed b (f i)) : Signed b (.array f) := by
  intro z hz
  cases hz with | array i hi => exact h i hi

theorem full (h : Signed b x) : Signed b (.full x) := by
  intro z hz
  cases hz with | full hi => exact h hi

theorem empty : Signed b .empty := by intro z hz; cases hz

theorem maybe (h : Signed b x) (e : x.maybe = some y) : Signed b y := by
  cases x <;> simp [Value.maybe] at e
  subst y; exact fun ⦃_⦄ hi => h (.full hi)

theorem inl (h : Signed b x) (e : x.out = .inl y) : Signed b y := by
  cases x <;> simp [Value.out] at e <;> subst y <;> intro z hz <;>
    first | exact h (.left hz) | cases hz

theorem inr (h : Signed b x) (e : x.out = .inr y) : Signed b y := by
  cases x <;> simp [Value.out] at e
  subst y; exact fun ⦃_⦄ hi => h (.right hi)

theorem read (h : Signed b x) (i : ℕ) : Signed b (x.read i) := by
  cases x <;> simp only [Value.read] <;> try (intro z hz; cases hz)
  split
  · exact fun ⦃_⦄ hi => h (.array _ hi)
  · intro z hz; cases hz

theorem pop {xs : List V} (h : ∀ y ∈ xs, Signed b y) : Signed b (Value.pop xs) := by
  cases xs with
  | nil => exact empty
  | cons y ys =>
    exact full (prod (h y (List.mem_cons_self ..))
      (stack (fun _ hy => h _ (List.mem_cons_of_mem _ hy))))

theorem scalar {z : ℤ} (h : z.natAbs ≤ 2^b) : Signed b (.int z) := by
  intro a ha; cases ha; exact h

theorem step (a : Instruction) (h : Signed b x) : Signed (b+1) (a.apply x) := by
  have g : Signed (b+1) x := h.mono (Nat.le_succ b)
  have sum : x.fst.integer.natAbs + x.snd.integer.natAbs ≤ 2^(b+1) := by
    rw [Nat.pow_succ,Nat.mul_two]
    exact Nat.add_le_add h.fst.integer h.snd.integer
  cases a <;> simp only [Instruction.apply]
  case iadd => exact scalar ((Int.natAbs_add_le ..).trans sum)
  case isub =>
    apply scalar
    rw [sub_eq_add_neg]
    exact (Int.natAbs_add_le ..).trans (by rw [Int.natAbs_neg]; exact sum)
  case izero => exact scalar (Nat.zero_le _)
  case ionem => exact scalar (Nat.two_pow_pos _)
  case fst => exact g.fst
  case snd => exact g.snd
  case some => exact g.full
  case left => intro z hz; cases hz with | left hi => exact g hi
  case right => intro z hz; cases hz with | right hi => exact g hi
  case read => exact g.fst.read _
  case emptyList => exact stack (by simp)
  case pop => exact pop g.items
  case push =>
    apply stack
    intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · exact g.fst
    · exact g.snd.items _ hy
  case inside => split; exact g.full; exact empty
  case separate =>
    split
    · intro z hz; cases hz with | left hi => exact g hi
    · intro z hz; cases hz with | right hi => cases hi
  all_goals first | exact g | intro z hz; cases hz

end Signed

def signedPolicy : History.Policy ℕ where
  Good := Signed
  Ext s m t := s ≤ t ∧ t ≤ s+m
  Static _ := True
  Safe _ _ := True
  refl _ := ⟨le_rfl,le_rfl⟩
  trans := by intros; omega
  more := by intros; omega
  mono := fun h hx => Signed.mono hx h.1
  nat := by intro _ _ _ _ _ _ hi; cases hi
  prod := Signed.prod
  fst := Signed.fst
  snd := Signed.snd
  inl := Signed.inl
  inr := Signed.inr
  some := Signed.maybe
  empty := fun {_} => Signed.empty
  full := Signed.full
  items := Signed.items
  stack := Signed.stack
  array := Signed.array
  step := fun {s a x} h _ => ⟨s+1,⟨Nat.le_succ _,le_rfl⟩,Signed.step a h⟩

def SignedRun (j : Journal V) (b : ℕ) : Prop :=
  (∀ e ∈ j.events, Signed b e.2 ∧ Signed b (e.1.apply e.2)) ∧ Signed b j.erase.eval.1

theorem signed_body {p : Setup.Compiler} (A B : Tab ℚ r n) (w : Fin n → ℚ) (ξ : Tape p r n)
    (ht : (run p (input A B w) ξ).2 ≤ b) :
    SignedRun (body p (input A B w) ξ) b := by
  let D := (p.run (r,n)).1.1
  let c := (p.run (r,n)).1.2
  let v : V := .prod (inputValue (input A B w)) (D.load ξ)
  have st : History.Static signedPolicy c :=
    static_of_within (k:=treePeak c) signedPolicy (fun _ _ => trivial)
      (Nat.lt_two_pow_self (n:=treePeak c)).le
  have hx : Signed 0 v := by
    apply Signed.prod
    · refine Signed.prod (Signed.array fun _ => Signed.array fun _ => ?_)
        (Signed.prod (Signed.array fun _ => Signed.array fun _ => ?_)
          (Signed.array fun _ => ?_)) <;> intro z hz <;> cases hz
    · have tape (E : Draw) (a : E.Space) : Signed 0 (E.load a) := by
        induction E with
        | empty | fair => intro z hz; cases hz
        | pair _ _ ih ik => exact Signed.prod (ih _) (ik _)
        | array _ _ ih => exact Signed.array fun i => ih (a i)
      exact tape _ ξ
  obtain ⟨t,he,hr,hf⟩ := coverage (s:=0) (x:=v) st hx (fun _ _ => trivial)
  have hh : (c.schedule v).eval.2 ≤ b := by
    rw [body_cost,body,erase_observe] at ht
    unfold c v D
    omega
  have hb : t ≤ b := by
    have e : t ≤ 0+(c.schedule v).eval.2 := he.2
    omega
  change SignedRun (observe c v) b
  rw [SignedRun,erase_observe]
  exact ⟨fun e h => ⟨Signed.mono (hr e h).1 hb,Signed.mono (hr e h).2 hb⟩,Signed.mono hf hb⟩

end WLMI.BodyHeight
