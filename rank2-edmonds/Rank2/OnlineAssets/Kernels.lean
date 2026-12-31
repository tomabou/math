import Rank2.OnlineAssets.Program
import Rank2.OnlineAssets.Linear
import Rank2.OnlineMerge.Pair

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineAssets
open Online Online.Ordinal
open Forest Forest.Circuit Forest.Circuit.Palette Polynomial
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {p t l u M : ℕ} {ε D : ℝ} {P Q : ℕ[X]} {R : UniformMM.Config}

variable {F : OnlineMerge.Fuse}

@[noinline,nospecialize] def linearRun (R : UniformMM.Config) (m k M N : ℕ) (J : Type)
    [Fintype J] [Address J] [Numbered J] [Listing J]
    (hj : Listing.fee (East m J) ≤ 16) :
    Tools (tools R m k M N J) 8192 := by
  have hf : Listing.fee (Line k) = 3 := rfl
  have hm : Listing.fee (Line m) = 3 := rfl
  refine ⟨?_,?_,?_,?_⟩
  · exact (tallRun R N M (I:=Line k) (J:=Line k) (S:=Line k) (c:=8192)
      (by omega)).up (by omega)
  · exact (tallRun R N M (I:=Line m) (J:=Line k) (S:=Line k) (c:=8192)
      (by omega)).up (by omega)
  · exact (wideRun R N M (I:=East m J) (J:=Line k) (S:=Line k) (c:=8192)
      (by omega)).up (by omega)
  · exact (gauss R N (I:=Line k) (J:=Line k) (c:=8192) (by omega)).up (by omega)

noncomputable def makeEngine (R : UniformMM.Config) (F : OnlineMerge.Fuse)
    (d m p M : ℕ) : Engine d m (Channel p) :=
  ⟨fun k => tools R m k M (2*width k) (Channel p),F d⟩

@[macro_inline] def makeRunner (R : UniformMM.Config) (h : OnlineMerge.PairEC F)
    (d m p M : ℕ) : Runner (makeEngine R F d m p M) 8192 :=
  ⟨fun s => linearRun R m s M (2*width s) (Channel p)
    (by change 7 ≤ 16;decide),h d⟩

noncomputable def catalogue (R : UniformMM.Config) (u : OnlineInner.Plan)
    (d m : ℕ) : Inner.Catalogue d m :=
  fun k _ => ⟨u.tell d k,u.showAt d k,tools R k k (Inner.side k) (Inner.side k) Unit⟩

@[macro_inline] def service {u : OnlineInner.Plan} (R : UniformMM.Config)
    (e : OnlineInner.Executes u c t) (d m k : ℕ) (hk : k ≤ m) :
    Service (catalogue R u d m k hk) (c+8192) t :=
  ⟨(e.tell d k).mono (Nat.le_add_right ..) le_rfl,
    (e.showAt d k).mono (Nat.le_add_right ..) le_rfl,
    (linearRun R k k (Inner.side k) (Inner.side k) Unit
      (by change 5 ≤ 16;decide)).mono (Nat.le_add_left ..)⟩

end Rank2.OnlineAssets

