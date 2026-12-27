import GeneralMatching.Peeling.WalkCode

/-! 記録の独立性の検査・分解・根間マッチング構成と操作数。 -/
namespace GM.Peel.P
open WM WM.Machine WM.Machine.Code
noncomputable section

def findA : Code ℝ (fun x : ℕ × Choice × Ports => Peel.findA x.1 x.2.1 x.2.2) :=
  backward arg.snd.snd (atom .none)
    (branch ((arg.fst.fst.pair (arg.fst.snd.fst.pair arg.snd.snd.fst)).seq marked)
      (arg.snd.snd.fst.unary .some) arg.snd.fst)

def path : Code ℝ (fun x : ℕ × Board × Choice × Ports => Peel.path x.1 x.2.1 x.2.2.1 x.2.2.2) :=
  let i := arg.snd.snd.fst
  let e := arg.snd.snd.snd
  let p := (arg.fst.fst.pair (arg.fst.snd.fst.pair e)).seq entry
  let j := (p.pair i).seq other
  scan arg.snd.snd.snd arg.snd.snd.fst
    ((arg.fst.fst.pair (arg.snd.fst.pair (i.pair (e.pair j)))).seq claim)

def checkRing : Code ℝ (fun x : ℕ × Board × Record × Ports =>
    Peel.checkRing x.1 x.2.1 x.2.2.1 x.2.2.2) :=
  let z := arg.snd.snd.fst
  let l := arg.snd.snd.snd
  caseOpt ((arg.fst.pair (z.fst.pair l)).seq findA) (z.fst.pair (l.binary z.snd .cons))
    (((arg.fst.fst.pair (arg.fst.snd.fst.pair
      (arg.fst.snd.snd.fst.fst.pair ((arg.snd.pair arg.fst.snd.snd.snd).seq Ring.P.turn)))).seq
       path).pair arg.fst.snd.snd.fst.snd)

def splitRings : Code ℝ (fun x : ℕ × Board × Choice × List Ports =>
    Peel.splitRings x.1 x.2.1 x.2.2.1 x.2.2.2) :=
  scan arg.snd.snd.snd (arg.snd.snd.fst.pair (atom .nil))
    ((arg.fst.fst.pair (arg.fst.snd.fst.pair arg.snd)).seq checkRing)

def test : Code ℝ (fun x : ℕ × List Item × First => Peel.test x.1 x.2.1 x.2.2) :=
  let v := arg.fst.pair (arg.snd.snd.fst.pair arg.snd.fst)
  let tab := (arg.fst.fst.pair arg.fst.snd.fst).seq load
  let done := ((arg.fst.fst.pair (tab.pair (arg.fst.snd.snd.snd.pair arg.snd))).seq
    splitRings).unary .some
  branch (v.seq ok) (caseOpt ((v.seq walk).seq outcome) (atom .none) done) (atom .none)

def compute : Code ℝ (fun x : ℕ × List Item => Peel.compute x.1 x.2) :=
  (arg.fst.pair (arg.snd.pair strip)).seq test

theorem findA_time (n : ℕ) (z : Choice) (l : Ports) :
    findA.time (n,z,l) ≤ 230*(n+1)*l.length+14 := by
  unfold findA
  apply le_trans (backward_le _ _ _ _ (151*n+145) ?_)
  · scalar_time; ring_nf; omega
  · intro p _ u
    have := marked_time n z p.1
    scalar_time; split <;> omega

theorem path_time (n : ℕ) (s : Board) (z : Choice) (l : Ports) :
    path.time (n,s,z,l) ≤ 900*(n+1)*l.length+25 := by
  unfold path
  apply le_trans (scan_le _ _ _ _ (880*(n+1)) ?_)
  · scalar_time; ring_nf; omega
  · intro p _ v
    have := entry_time n s p.2
    have := claim_time n v p.1 p.2 (Peel.other (Peel.entry n s p.2) p.1)
    unfold other; scalar_time
    omega

theorem checkRing_time (n : ℕ) (s : Board) (z : Record) (l : Ports) :
    checkRing.time (n,s,z,l) ≤ 1300*(n+1)*l.length+180 := by
  have := findA_time n z.1 l
  unfold checkRing; rw [time_caseOpt]
  cases Peel.findA n z.1 l with
  | none => simp only [Option.elim]; scalar_time; simp only [Nat.mul_assoc] at *; omega
  | some i =>
    have turn := Ring.P.turn_time i l
    have v := (path_time n s z.1 (GM.turn i l)).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ (turn_length i l)) _)
    simp only [Option.elim]; scalar_time; ring_nf at *; omega

theorem splitRings_time {g : Ends} {E : Nodes} {q : List Ports} (n : ℕ)
    (s : Board) (z : Choice) (h : Packing g E q) :
    splitRings.time (n,s,z,q) ≤ 1550*(n+1)*E.card + 35 := by
  unfold splitRings
  apply le_trans (scan_sum _ _ _ _ List.length (1300*(n+1)) 215 ?_)
  · scalar_time; rw [h.size]; have := h.num; ring_nf; omega
  · intro l _ x; have := checkRing_time n s x l; scalar_time; omega

theorem test_time {g : Ends} {E R A B : Nodes} {n : ℕ} {w : List Item} {a : First}
    (ft : Fit g n E) (c : Catalog E (row g) w)
    (h : FirstInv g E n a R A B) (no : ∀ i ∈ seen g R, deg g R i ≠ 1) :
    test.time (n,w,a) ≤ 6600*(n+1)*w.length + 250 := by
  have yes := ok_time n a.1 w
  let z := Peel.walk n a.1 w
  have cost := walk_time n a.1 w
  have out := outcome_time z
  unfold test
  rw [time_branch]
  split
  · next hv =>
    have check := Peel.run h.table ((ok_iff ft c h no).mp hv) w
      ((Finset.card_le_card h.sub).trans_eq c.length.symm)
    rw [time_caseOpt]
    cases eq : Peel.outcome (Peel.walk n a.1 w) with
    | none => simp only [Option.elim]; scalar_time; unfold z at out; simp only [Nat.mul_assoc] at *; omega
    | some q =>
      rw [eq] at check
      have many := (Finset.card_le_card h.sub).trans_eq c.length.symm
      have ht := splitRings_time n (Peel.load n w) a.2 (show Packing g R q from check)
      have lim := ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ many) _)
      have hd := load_time n w
      simp only [Option.elim]; scalar_time; unfold z at out; simp only [Nat.mul_assoc] at *; omega
  · scalar_time; simp only [Nat.mul_assoc] at *; omega

theorem compute_time {g : Ends} {E : Nodes} {n : ℕ} {w : List Item}
    (ft : Fit g n E) (c : Catalog E (row g) w) :
    compute.time (n,w) ≤ 11400*(n+1)*w.length + 320 := by
  obtain ⟨_,_,_,h,no⟩ := strip_steps ft w (first_start ft c) (.inl c.length.ge)
  have ht := test_time ft c h no
  have cost := strip_time n w
  unfold compute
  scalar_time; unfold Peel.strip; simp only [Nat.mul_assoc] at *; omega

end
end GM.Peel.P
