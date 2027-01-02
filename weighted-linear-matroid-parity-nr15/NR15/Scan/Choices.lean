import NR15.Scan.Posts

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Scan

open NR53 NR53.Front
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {X Y : Type}
  {T : ι → ℝ} {i j k l n m h b p q : ℕ} {a : Desk F} {x : Front.Data F}
  {z : Front.Job F} {u v : Mem ℕ} {r : Mem Bool} {s : Ids}
variable {σ : Mem ℕ} {b₀ : Info} {a₀ : ℕ × ℕ × F}

abbrev Lists4 := (Ids × Ids) × (Ids × Ids)
def options (x : Front.Data F) (σ : Mem ℕ) : Lists4 :=
  ((enumerate (keep x σ) x.1.1, enumerate (keep x σ) x.1.2),
   (enumerate (fun _ => true) x.1.1, enumerate (fun _ => true) x.1.2))

def pick (x : Front.Data F) (h j : ℕ) (l : Lists4) :=
  let v := if x.2.1 j = h then l.1 else l.2
  if j < x.1.2 then v.1 else v.2

theorem picked : pick x h i (options x σ) = batch x h σ i := by
  by_cases a : x.2.1 i = h <;> by_cases b : i < x.1.2 <;>
    simp [pick,batch,Front.width,options,a,b] <;> congr 1 <;> funext j <;> simp [take,a]

abbrev Request (F : Type) := Front.Data F × Mem ℕ
theorem pay_options (d : ι → Request F) (b : Budget T)
    (p : ∀ i, ((d i).1.1.1:ℝ) ≤ T i) (q : ∀ i, ((d i).1.1.2:ℝ) ≤ T i) :
    Paid F d (fun i => options (d i).1 (d i).2) T := by
  have f := Fixed.var (F:=F) (X:=Request F)
  have g := Fixed.var (F:=F) (X:=Request F × ℕ)
  have w := fix_keep g.fst.fst g.fst.snd g.snd
  exact ((f.fst.fst.fst.enumerate w d b p).pair
    (f.fst.fst.snd.enumerate w d b q)).pair
      ((f.fst.fst.fst.enumerate (.bit true) d b p).pair
        (f.fst.fst.snd.enumerate (.bit true) d b q))

def order (σ : Mem ℕ) (h : ℕ) (z : Front.Job F) :=
  (raw σ z, batch z.1.1 h σ (point z))

def offered (σ : Mem ℕ) (h : ℕ) (z : Front.Job F) :=
  (raw σ z,h,options z.1.1 σ)

theorem pay_order {A : ι → Front.Job F} {P : ι → Mem ℕ} {H : ι → ℕ} (b : Budget T) :
    Paid F (fun i => offered (P i) (H i) (A i)) (fun i => order (P i) (H i) (A i)) T := by
  have f : Fixed F (fun t : Issue F × ℕ × Lists4 =>
      (t.1,pick t.1.2.1.1 t.2.1 t.1.2.2.2 t.2.2)) := by circuit
  exact (f.paid _ b).congr (fun _ => Prod.ext rfl picked)


end NR15.Scan
