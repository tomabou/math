import Rank2.OnlineBatch.SliceGroup

/-! Compute one panel. Its scan of the original rows is paid by
the first copy of a zero row of the output matrix. -/
set_option autoImplicit false
namespace Rank2.Online.Batch
open Large Listing
variable {n m a c : ℕ} {I U T : Type}
    [Fintype I] [Address I] [Listing I] [Fintype U] [Address U] [Listing U] [DecidableEq U]
    [Fintype T] [Address T] [Listing T]

theorem four_bound (a n m : ℕ) (hm : m ≤ n*4) :
    listCost a m ≤ listCost (8*a) n := by
  have ht : limit (n*4) ≤ 2*limit n := by
    have h₁ := limit_twice n
    have h₂ := limit_twice (n*2)
    rw [Nat.mul_assoc,show 2*2=(4:ℕ) from rfl] at h₂
    have hv : 2 ≤ limit n := by unfold limit;omega
    omega
  have h := Nat.mul_le_mul ((limit_mono hm).trans ht)
    (by omega : m+1 ≤ 4*(n+1))
  unfold listCost
  rw [Nat.mul_assoc 512]
  refine le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h)) ?_
  exact le_of_eq (by ring)

omit [Address I] [Address U] [Address T] [Listing I] [Listing U] [Listing T] in
theorem supply_price (f : I ↪ Fin n × U) (l : List I) (hu : 0 < Fintype.card U) :
    AtLeast (Chunks.supply (T:=T) f l) (Fintype.card T+1) := by
  induction l with
  | nil =>
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp hu
    let p : Code (Mat I T) (Table T Scalar) := .tab fun _ => .lit false
    have hp : AtLeast p (Fintype.card T) := AtLeast.tab _
    intro K _ _ h x
    exact le_trans ((Nat.add_le_add (hp h x) (show 1 ≤ 2 by decide))) <|
      Finset.single_le_sum (f:=fun _ : U => (p.run h x).work+2)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  | cons i l ih =>
    intro K _ _ h x
    have hx := ih h x
    simp only [Chunks.supply,Code.run,Run.bind_work]
    omega

@[macro_inline] def supply (f : I ↪ Fin n × U) (l : List I)
    (hc : fee U+fee T+6 ≤ c := by decide) :
    EC (Chunks.supply (T:=T) f l) c (fee U+1) :=
  descendList (P:=fun t => EC (Chunks.supply (T:=T) f t) c (fee U+1))
    (fun _ => by rw [Chunks.supply];emit_ec)
    (fun i _ next => by
      rw [Chunks.supply]
      exact (EC.write (next ()) (EC.addr _ (by omega)) (EC.atIdx EC.arg i (by omega))
        (by omega)).mono le_rfl (Nat.zero_le _)) l

@[macro_inline] def partCode (f : I ↪ Fin n × U) (i : Fin n)
    (hi : Fintype.card I ≤ 4*width m) (hu : 0<Fintype.card U)
    (hc : fee U+8*fee I+20 ≤ c := by decide) :
    EC (Chunks.partCode (T:=Line m) f i) c (fee U+8*fee I+10) := by
  let a := 8*(fee I+1)
  refine EC.mono (c:=c-a+a) (a:=fee U+1+a+1) ?_
    (by unfold a;omega) (by unfold a;omega)
  rw [Chunks.partCode]
  let p := fun i' : I => decide ((f i').1 = i)
  refine EC.prepareEq (n:=Fintype.card (Line m)+1)
    (fun _ => selected p) (chunk_order f i)
    ((selected_work p).trans (four_bound _ _ _ ?_)) (selected_ok p).2.2 ?_
    (supply_price f _ hu)
  · rw [line_card]
    unfold width at hi
    omega
  intro t ht
  rw [← ht]
  exact supply f t (by change fee U+3+6 ≤ c-a;unfold a;omega)

end Rank2.Online.Batch
