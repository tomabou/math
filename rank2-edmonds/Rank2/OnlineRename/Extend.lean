import Rank2.OnlineRename.Make

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineRename
open Online Online.Ordinal
open Forest Forest.Epoch UniformForest OnlineFrame OnlineStrips
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {p t v u : ℕ} {s : Lane m p} {Y : Memory m p}
    {e : I → Line m} {r : Registers A s d n} {W : Support m}
    {key : Address I}

open UniformDense (Post)

def fee (u : Indexed I key) := @Listing.fee I u.addr u.listing

theorem init_fee (n : ℕ) : fee (init n).val = 1 := rfl

theorem compact_fee [Fintype I] (u : Indexed I key) : fee (compact u) = 1 := by
  rw [compact,compress_eq,init_fee]

abbrev More (I : Type) (key : Address I) (t : ℕ) :=
  letI : Address I := key
  Indexed (I ⊕ Fin t) inferInstance

@[macro_inline] def extend (u : Indexed I key) (t : ℕ) (hf : fee u + 2 ≤ 32) :
    Run (More I key t) := by
  letI := u.dec
  letI := u.numbering
  letI := u.addr
  letI := u.listing
  letI : Ranked I := by
    change @Ranked I u.numbering u.addr
    rw [u.correct]
    exact u.ranked
  have ht : Listing.fee (I ⊕ Fin t) ≤ 32 := by
    change fee u+1+1 ≤ 32
    omega
  exact Eq.mp (congrArg (fun k => Run (More I k t)) u.correct)
    (pack (I ⊕ Fin t) ht)

theorem extend_ok [Fintype I] (u : Indexed I key) (t : ℕ) (hf : fee u + 2 ≤ 32) :
    Post (extend u t hf) (cost (Fintype.card I+t)) 0 (fun _ => True) := by
  letI := u.dec
  letI := u.numbering
  letI := u.addr
  letI := u.listing
  letI : Ranked I := by
    change @Ranked I u.numbering u.addr
    rw [u.correct]
    exact u.ranked
  have ht : Listing.fee (I ⊕ Fin t) ≤ 32 := by
    change fee u+1+1 ≤ 32
    omega
  suffices ∀ k (e : u.addr = k),
      Post (Eq.mp (congrArg (fun z => Run (More I z t)) e) (pack (I ⊕ Fin t) ht))
        (cost (Fintype.card I+t)) 0 (fun _ => True) from this _ u.correct
  rintro _ rfl
  have he := pack_ok (I:=I ⊕ Fin t) ht
  rw [Fintype.card_sum,Fintype.card_fin] at he
  exact he

end Rank2.OnlineRename

