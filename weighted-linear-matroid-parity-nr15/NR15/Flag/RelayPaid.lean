import NR15.Flag.Relay

/-! Cost of a complete star call as a uniform operation. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Relay
open NR53 NR15.Run Finset NR15.Root NR15.Root.Loom NR15.Root.Flag
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {ι : Type} {T : ι → ℝ} {n : ℕ} {t : ℝ}


variable {x : ι → Input F} {s : ι → Package F} {w : ι → ℕ}

theorem paid_request (h : ∀ i, Sized (x i) (T i)) : Paid F x (request ∘ x) T := by
  have u : Budget T := fun i => (h i).lo
  have q := Paid.input (F:=F) (a:=x) (T:=T)
  have e := q.fst.fst.fst.seq (PairGrid.paid_seed u
    (fun i => (h i).total) (fun i => (h i).full) (fun i => (h i).black))
  exact ((e.pair q.fst.fst.snd).pair q.fst.snd).pair
    (q.snd.fst.fst.pair (((Fixed.bit true).paid x u).pair q.fst.fst.fst.fst.snd.snd))

theorem paid_done (h : ∀ i, Cost (x i) (s i) (w i) (T i))
    (p : Paid F x s T) : Paid F x (fun i => done (x i) (s i)) T := by
  have u : Budget T := fun i => (h i).lo
  have v : Budget (fun i => (w i:ℝ)) := fun i => by change 1 ≤ (w i:ℝ); exact_mod_cast (h i).unit
  have q := Paid.input (F:=F) (a:=x) (T:=T)
  have k : Paid F x (fun i => Roster.board (answer (x i) (s i))) T :=
    (q.snd.snd.fst.fst.pair p).seq (Roster.paid_board u (fun i => (h i).heavy))
  have b : Paid F x (fun i => envelope (x i) (s i)) T :=
    (k.pair (q.snd.fst.fst.pair
      (Fixed.var.snd.fst.snd.asInt.paid x u))).pair q.snd.snd.snd
  exact b.seq (Bundle.paid_emit u v (fun i => (h i).heavy)
    (fun i => (h i).pay) (fun i => (h i).other) (fun i j m => Nat.cast_le.mpr ((h i).width j m)))

theorem paid (J : Solver F) : Bill F (Runs J) := by
  apply Bill.uniform
  intro I x y T t
  choose n s w p u v a using t
  have b := (paid_request (fun i => (v i).toSized)).seq (J.pay.paid
    (b:=s) (fun i => ⟨n i,p i,u i⟩))
  exact (paid_done v b).congr a

end NR15.Flag.Ordered.Relay

