import NR15.Loom.Tempo

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Loom

open NR53 NR53.Front NR15.Rake Finset
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {X V : Type} {T : ι → ℝ}
  {i j k l n m h r t : ℕ} {a : Desk F} {x : Front.Data F}
  {y : Drive F} {z : MapData F} {f : Mem ℕ}

abbrev Pair (F : Type) := Drive F × MapData F

set_option maxHeartbeats 1000000 in
theorem pay_time (s : ι → Pair F)
    (w : ∀ i, Limit (s i).1.1.1 (T i))
    (q : ∀ i, coherent (s i).1.1.1 (s i).2) :
    Paid F s (fun i => ticks (s i).1 (s i).2) T := by
  have b : Budget T := fun i => (w i).one
  have d := Fixed.var (F:=F) (X:=Pair F)
  have a := Fixed.var (F:=F) (X:=Pair F × ℕ)
  have j := Run.smaller (due_cost a.fst.fst a.fst.snd a.snd)
    (base_limit_cost a.fst.fst a.fst.snd a.snd)
  have v := d.fst.snd.snd.fst.minimum d.fst.fst.fst.fst.fst j s b (fun i => (w i).total)
  have t := Paid.input.pair ((d.fst.fst.fst.paid s b).seq (pay_atlas _
    b (fun i => (w i).total) (fun i => (w i).black)))
  have e := Fixed.var (F:=F) (X:=Pair F × Layout)
  have z := Fixed.var (F:=F) (X:=(Pair F × Layout) × ℕ)
  have l := (z.fst.snd.pair z.snd).seq fix_index
  have m := edge_limit_cost z.fst.fst.fst z.fst.fst.snd l.snd l.fst
  have r : Budget (fun i => (3:ℕ)*T i) := fun i => by push_cast; linarith [b i]
  have c := t.seq ((e.fst.fst.snd.snd.fst.minimum (e.snd.seq fix_size) m _
    r (fun i => (w i).bill)).grow 3 (fun _ => le_rfl))
  exact ((v.pair c).seq ((Run.smaller Fixed.left Fixed.right).paid _ b)).congr
    (fun i => match_time (q i))

theorem pay_travel (s : ι → Drive F)
    (w : ∀ i, Limit (s i).1.1 (T i)) (q : ∀ i, clean (s i).1.1)
    (p : ∀ i, Scan.Sound (litData (s i))) :
    Paid F s (fun i => travel (s i)) T := by
  have t := root s w q p
  exact t.pair ((Paid.input.pair t).seq (pay_time _ w (fun i => aligned (s i))))


end NR15.Loom
