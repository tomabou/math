import NR15.Tier.FoldTrack
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Fold
open NR53 NR53.Packing NR53.Phys NR53.Phys.Bands NR53.Front Finset NR15.Run
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n d f k l m b : ℕ}
  {x : Cabinet F} {i j a : Fin n}

variable {q r s : Slot x} {p : Level.Sound n x}

variable {I : Type*} {X Y : Type} {u : I → Cabinet F} {t : I → ℕ} (p₀ : ∀ i, Level.Sound (t i) (u i))

namespace Track

def sort (w : Book F) (v : Mem ℕ) :=
  bucket v (codes w.2 v (heads w v)) w.2.1
def paths (x : Cabinet F) := sort (book x) (levels (book x))

theorem count (p : Level.Sound n x) (k : ℕ) :
    (paths x k).1 = #(group p k) := by
  rw [paths,sort,bucket_count,show (book x).2 = Level.directory x from rfl]
  apply Names.card
  apply names_iff _ (enumerate_spec _ _)
  intro q
  simp [levels_eq p,group,eq_comm]

theorem get (p : Level.Sound n x) (q : Slot x) :
    (paths x (lev p q)).2 #(before p q) = q.val := by
  rw [paths,sort,show (book x).2 = Level.directory x from rfl,← codes_eq p,← levels_eq p q]
  apply bucket_where _ _ _ _ q.isLt
  intro j l
  let r : Slot x := ⟨j,l⟩
  have a := levels_eq p r
  have b := codes_eq p r
  change levels (book x) q.val = levels (book x) r.val → _
  rw [levels_eq p,a,codes_eq p]
  exact fun e m => congrArg Fin.val (rank_unique e (m.trans b))

theorem packed (p : Level.Sound n x) : Packed p (paths x) := by
  intro k
  have c := count p k
  have u (q : Bucket p k) : #(before p q.val) < (paths x k).1 :=
    (before_lt p q.val).trans_eq (by rw [q.property,c])
  let f : Bucket p k → Fin (paths x k).1 := fun q => ⟨_,u q⟩
  have b : Function.Bijective f := by
    refine (Fintype.bijective_iff_injective_and_card f).mpr ⟨?_,?_⟩
    · exact fun q r h => Subtype.ext (rank_unique (q.property.trans r.property.symm)
        (congrArg Fin.val h))
    rw [Fintype.card_fin,c]
    exact Fintype.card_subtype _
  let e := Equiv.ofBijective f b
  have d (j : Fin (paths x k).1) : #(before p (e.symm j).val) = j.val :=
    congrArg Fin.val (e.apply_symm_apply j)
  refine ⟨e.symm,fun j => ?_,fun i j h => ?_⟩
  · have l := get p (e.symm j).val
    rw [d j,(e.symm j).property] at l
    exact l
  exact (d i).symm.trans ((consecutive h).trans (congrArg Nat.succ (d j)))

include p₀

theorem pay_heads :
    Paid F (fun i => titled (u i)) (fun i => heads (book (u i)) (levels (book (u i))))
      (fun i => Level.rate (u i)) := by
  apply pay_slots (z:=fun i => titled (u i))
    (f:=fun i q => (NR53.enumerate (near (book (u i)) (levels (book (u i))) q)
      (slots u i)).2 0) p₀ (.num 0) (Fixed.var.fst.snd.fst.paid _ (fun _ => Level.rate_ge _))
  have e : Fixed F (fun z : ((Book F × Mem ℕ) × ℕ) × ℕ =>
      near z.1.1.1 z.1.1.2 z.1.2 z.2) := by circuit
  have b : Budget (fun j : Tick (slots u) => unit (u j.1)) := fun _ => unit_budget _
  exact (Fixed.enumerate Fixed.var.fst.fst.snd.fst e
    (fun j : Tick (slots u) => (titled (u j.1),j.2.val)) b
    (fun j => unit_slots (p₀ j.1))).thenFixed (Fixed.var.snd.get (.num 0)) b

def numbered (w : Book F) (l : Mem ℕ) := (w.2.1,l,codes w.2 l (heads w l))

theorem pay_numbered :
    Paid F (fun i => titled (u i)) (fun i => numbered (book (u i)) (levels (book (u i))))
      (fun i => Level.rate (u i)) := by
  have b : Budget (fun i => Level.rate (u i)) := fun _ => Level.rate_ge _
  have a := Fixed.var (F:=F) (X:=Book F × Mem ℕ)
  refine (a.fst.snd.fst.paid _ b).pair ((a.snd.paid _ b).pair ?_)
  apply (Paid.input.pair (pay_heads p₀)).seq
  let z := fun i => (titled (u i),heads (book (u i)) (levels (book (u i))))
  apply pay_slots (z:=z)
    (f:=fun i q => (NR53.enumerate (earlier (Level.directory (u i)) (levels (book (u i))) (z i).2 q)
      (slots u i)).1) p₀ (.num 0) (Fixed.var.fst.fst.snd.fst.paid _ b)
  have e : Fixed F (fun z : (((Book F × Mem ℕ) × Mem ℕ) × ℕ) × ℕ =>
      earlier z.1.1.1.1.2 z.1.1.1.2 z.1.1.2 z.1.2 z.2) := by circuit
  exact (Fixed.enumerate Fixed.var.fst.fst.fst.snd.fst e
    (fun j : Tick (slots u) => (z j.1,j.2.val)) (fun _ => unit_budget _)
    (fun j => unit_slots (p₀ j.1))).fst

theorem pay_paths :
    Paid F (fun i => book (u i)) (fun i => paths (u i))
      (fun i => Level.rate (u i)) := by
  have e : Fixed F (fun z : ((ℕ × Mem ℕ × Mem ℕ) × ℕ) × Mem Ids =>
      arrange z.1.1.2.1 z.1.1.2.2 z.1.2 z.2) := by circuit
  apply (Paid.input.pair (pay_levels p₀)).seq
  apply (pay_numbered p₀).seq
  exact Fixed.payScan Fixed.var.fst (((Fixed.num 0).pair (Fixed.num 0).empty).empty) e
    (fun i => numbered (book (u i)) (levels (book (u i))))
    (fun _ => Level.rate_ge _) (fun i => rate_slots (p₀ i))

end Track
end NR15.Tier.Fold
