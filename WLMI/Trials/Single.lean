import WLMI.Trials.Screen

/-! # Three alphabet sources sharing a checked candidate routine -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Uniform
open Function Finset LV Model WLMI.Flag
variable {K : Type} [Field K] {r n m l d p a b t u j k : ℕ}
open Scalar Model.Build
variable [DecidableEq K] {X : Type}
variable {T E : Type} [Field T] [Field E] [Algebra T E] [DecidableEq T] {c : Ticket d}

open Skin.Final
variable {L : Type} [Field L] [DecidableEq L]
open Border
variable {Z : Type} {v : ℕ} {D F : Tab K r n} {w : Wt n} {x : Dummy.Points r}

variable (B : Book r n l b t)

def Book.call : Jet K (WithAlphabet K r n l) (SignedPrice n) := (B.get (Twin.world K)).jet

set_option linter.dupNamespace false in
set_option linter.defProp false in
def _root_.WLMI.Twin.Proofs.WLMI.Uniform.Book.call {K parallel_K : Type}
    (evidence_K : Twin.Link K parallel_K) [Field K] [parallel_f : Field parallel_K]
    {r n l b t : ℕ} [DecidableEq K] [parallel_d : DecidableEq parallel_K]
    (B : Book r n l b t) :=
  (B.joint (Twin.world K) (Twin.world parallel_K) evidence_K).choose

def byRadix : Jet K (WLMI.Input K r n × Unit) (SignedPrice n) :=
  (B.call (K:=K)).input (pair (radixCode l) (atom .fst))

def byMix : Jet K (WLMI.Input K r n × Coins r n) (SignedPrice n) :=
  (B.call (K:=K)).input (pair (randomCode l) (atom .fst))

mirror_code WLMI.Uniform.byRadix
mirror_code WLMI.Uniform.byMix

def mixTape (r n : ℕ) : Source (Coins r n) := .array (r*n+r*n) .fair

mirror_code WLMI.Uniform.mixTape

theorem radix_ok (Q : MM.Square) (B : Book r (Dummy.size r n) l b t)
    (h : Room K l) (z : Unit) :
    (byRadix B).Gives l (padded x D F w,z) b (Skin.Final.quota r n l (rate Q l) t)
      (Claim (padded x D F w)) := by
  have he := (B.get (Twin.world K)).good _ (padded x D F w) _ h.distinct
    (Dummy.ident_coord true x D) (Dummy.ident_coord false x F)
  have hi := Jet.Gives.input (x:=(padded x D F w,z)) (pair (radixCode l) (atom .fst)) he
  apply hi.loosen _ le_rfl
  have := Nat.le_mul_of_pos_left t (pace_pos (rate Q l))
  unfold Skin.Final.quota; ring_nf at this ⊢; omega

theorem mix_ok (Q : MM.Square) (B : Book r (Dummy.size r n) l b t)
    (z : Coins r (Dummy.size r n)) (h : Distinct (randomWord l (padded x D F w) z)) :
    (byMix B).Gives l (padded x D F w,z) b (Skin.Final.quota r n l (rate Q l) t)
      (Claim (padded x D F w)) := by
  have he := (B.get (Twin.world K)).good _ (padded x D F w) _ h
    (Dummy.ident_coord true x D) (Dummy.ident_coord false x F)
  have hi := Jet.Gives.input (x:=(padded x D F w,z)) (pair (randomCode l) (atom .fst)) he
  apply hi.loosen _ le_rfl
  have := Nat.le_mul_of_pos_left t (pace_pos (rate Q l))
  unfold Skin.Final.quota; ring_nf at this ⊢; omega

private theorem allowance_aux {z : ℕ} (h : 2000*z*(l+1) ≤ u) :
    600*(n+1)*(r+1)*z*(l+1)+2000*z+10+(pace u*t+7)+3 ≤
    10000*(n+1)*(r+1)*((u+1)+(l+1)^2)+pace u*t := by
  have hf := Nat.mul_le_mul_left ((n+1)*(r+1)) h
  have hg := Nat.mul_le_mul_left ((n+1)*(r+1)) (show 2000*z ≤ u from
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans h)
  ring_nf at hf hg ⊢; omega

theorem roll_quota (Q : MM.Square) (hd : 0 < d) (hh : d ≤ 2*l) :
    rollTime r (Dummy.size r n) d l (rate Q l) t ≤ Skin.Final.quota r n l (rate Q l) t := by
  have ht := (Nat.le_add_right _ _).trans (allowance Q hd hh)
  have he := (Nat.mul_le_mul_right (l+1) (Nat.mul_le_mul_left 2000
    (Nat.pow_le_pow_right (by omega : 0 < d+1) (by decide : 2 ≤ 6)))).trans ht
  exact allowance_aux he

theorem roll_ok [Fact p.Prime] [CharP K p] (Q : MM.Square)
    (B : Book r (Dummy.size r n) l b t) (hl : 0 < l) (hd : d.Prime)
    (hlt : l < d) (hh : d ≤ 2*l) (hi : Inside (ground K p l) (padded x D F w))
    (z : Roll d) (hz : Good p (ticket d z)) :
    (rollTrial B Q hd.pos).Gives l (padded x D F w,z) b (Skin.Final.quota r n l (rate Q l) t)
      (Claim (padded x D F w)) := by
  let _ : NeZero d := ⟨hd.ne_zero⟩
  let S := ground K p l
  obtain ⟨g⟩ := generator (K:=K) hd hlt hz
  have he := roll_embedded B g Q hd.pos hlt.le hh hl S.subtype
    (x:=narrow S (padded x D F w) hi)
    (Dummy.ident_coord true x D) (Dummy.ident_coord false x F)
  exact he.loosen (roll_quota Q hd.pos hh) le_rfl

end WLMI.Uniform
end

/-!
# One objective, with no characteristic test

The program runs ordinary binary digits, a random mixture of entries,
and a random relation of prime degree. The characteristic and the small
subfield occur only in the proof of the success bound.
-/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Uniform
open Function Finset LV Model WLMI.Flag
variable {K : Type} [Field K] {r n m l d p a b t u j k : ℕ}
open Scalar Model.Build
variable [DecidableEq K] {X : Type}
variable {T E : Type} [Field T] [Field E] [Algebra T E] [DecidableEq T] {c : Ticket d}

open Skin.Final
variable {L : Type} [Field L] [DecidableEq L]
open Border
variable {Z : Type} {v : ℕ} {D F : Tab K r n} {w : Wt n} {x : Dummy.Points r}

variable (E₀ : Gauss.Rect K r r a) (R : MM.Product K r (Dummy.size r n) r v)
    (B : Book r (Dummy.size r n) l b t) (Q : MM.Square) (hr : 0 < r) (hd : d.Prime)

def single :=
  let c := Skin.Final.quota r n l (rate Q l) t
  merge (screen E₀ R hr .empty (byRadix B) c)
    (merge (screen E₀ R hr (mixTape r (Dummy.size r n)) (byMix B) c)
      (screen E₀ R hr (LV.bits (3*d) d) (rollTrial B Q hd.pos) c))

mirror_code WLMI.Uniform.single

theorem single_safe :
    Safe (single E₀ R B Q hr hd) (padded x D F w) (honest D F w) :=
  merge_safe (screen_safe E₀ R hr _ _ _) (merge_safe (screen_safe E₀ R hr _ _ _) (screen_safe E₀ R hr _ _ _))

def singleFee (r n a v t : ℕ) :=
  let f := screenFee r n a v t
  f+(f+f+20)+20

theorem single_fast (hh : d ≤ 2*l) (y : Full K r n) :
    LV.Fast (single E₀ R B Q hr hd) y (singleFee r n a v (Skin.Final.quota r n l (rate Q l) t)) := by
  have ht := (B.get (Twin.world K)).cost.trans (Skin.Final.enoughTime r n l (rate Q l) t)
  apply merge_fast
  · exact screen_fast E₀ R hr .empty (byRadix B)
      (by unfold Source.cost Skin.Final.quota; ring_nf; omega) ht y
  apply merge_fast
  · exact screen_fast E₀ R hr (mixTape r (Dummy.size r n)) (byMix B)
      (by simp only [mixTape,Source.cost,Skin.Final.quota]; ring_nf; omega) ht y
  · have hh' := Nat.pow_le_pow_left hh 2
    exact screen_fast E₀ R hr (LV.bits (3*d) d) (rollTrial B Q hd.pos)
      (by simp only [LV.bits,Source.cost,Skin.Final.quota]; ring_nf at hh' ⊢; omega)
      ((roll_cost B Q hd.pos).trans (Skin.Final.enoughTime ..)) y

variable [Fintype (byRadix (K:=K) B).Space] [Fintype (byMix (K:=K) B).Space] [Fintype (rollTrial (K:=K) B Q hd.pos).Space]

theorem single_success (hl : 0 < l) (hlt : l < d) (hh : d ≤ 2*l)
    (hx : Dummy.Hits K x) (hb : 2*b ≤ 2^l) :
    LV.Success (single E₀ R B Q hr hd) (padded x D F w) (8*d) := by
  have hd' := hd.pos
  have large (h : Room K l) : LV.Success (single E₀ R B Q hr hd) (padded x D F w) (8*d) := by
    apply merge_success
    left
    have hh₀ : Fintype.card Unit ≤ 1 * mass (fun _ : Unit => True) := by simp [mass]
    exact (screen_success E₀ R hr .empty (byRadix B) hx hb hh₀
      (fun z _ => radix_ok Q B h z)).relax (by omega)
  obtain ⟨p,hp⟩ := CharP.exists K
  rcases CharP.char_is_prime_or_zero K p with hp'|rfl
  · rcases lt_or_ge p (2^l) with hsmall|hbig
    · let _ : Fact p.Prime := ⟨hp'⟩
      apply merge_success
      right
      apply merge_success
      by_cases hi : Inside (ground K p l) (padded x D F w)
      · right
        have hpd := hsmall.trans (Nat.pow_lt_pow_right (by decide) hlt)
        exact (screen_success E₀ R hr (LV.bits (3*d) d) (rollTrial B Q hd.pos) hx hb
          (roll_mass hd hpd) (roll_ok Q B hl hd hlt hh hi)).relax (by omega)
      · left
        exact (screen_success E₀ R hr (mixTape ..) (byMix B) hx hb
          (word_rich hi) (mix_ok Q B)).relax (by omega)
    · exact large (Scalar.room K hbig)
  · let _ := CharP.charP_to_charZero K
    exact large (Room.of_char_zero _)

end WLMI.Uniform
end
