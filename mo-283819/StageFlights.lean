import StageEngine

namespace Mo283819
set_option maxHeartbeats 3000000
open Particle

private theorem fst_pair (a : Particle) (b : ℤ) : (a,b).1 = a := rfl
private theorem snd_pair (a : Particle) (b : ℤ) : (a,b).2 = b := rfl

-- At the messenger site, the only variable information is which markers
-- share that site. The finite collision table then reduces by computation.
macro "checkFrameCollision" : tactic => `(tactic| (
  apply frame_collision
  · rfl
  · rfl
  · rfl
  · simp only [frame, layout, List.foldr_cons, List.foldr_nil, snd_pair,
      fst_pair, if_pos rfl]
    split_ifs <;> first | decide | omega
  · intro x hx
    first | rfl | (dsimp at hx; simp [frame, layout, hx])
))

macro "checkFrameBounds" : tactic => `(tactic| (
  apply frame_fits <;> (try simp only [snd_pair]) <;> omega
))

macro "checkFlight" post:term : tactic => `(tactic| (
  apply bounded_event (post := $post)
  · omega
  · checkFrameCollision
  · simp only [stream_frame, slide, velocity, fst_pair, snd_pair, mul_zero,
      mul_one, add_zero, Nat.cast_one] <;> congr 2 <;> omega
  · intros
    first | omega | (simp only [stream_frame, slide, velocity, fst_pair, snd_pair, mul_zero,
      mul_one, add_zero]; checkFrameCollision)
  · checkFrameBounds
  · intros
    first | omega | (simp only [stream_frame, slide, velocity, fst_pair, snd_pair, mul_zero,
      mul_one, add_zero]; checkFrameBounds)
))

def clockFrame (R C d : ℕ) : Config :=
  if d = 0 then frame (radius,R) (count,C) (down,0) (seekCount,1)
  else frame (radius,R) (count,C) (down,d) (out, (d : ℤ)+1)

theorem countdown_step (R C d : ℕ) (hC : 3 ≤ C) (hR : 2*C ≤ R)
    (hd : d+1 ≤ C) :
    Run R (3*(R : ℤ)) (2*(R-(d+1))+1) (clockFrame R C (d+1)) (clockFrame R C d) := by
  let x : ℤ := d+1
  have hx : x = (d : ℤ)+1 := rfl
  have hxd : 0 < x := by omega
  have hxC : x ≤ C := by omega
  have hR' : (2 : ℤ)*(C : ℤ) ≤ R := by exact_mod_cast hR
  have hC' : (3 : ℤ) ≤ C := by exact_mod_cast hC
  have hxCast : ((d+1 : ℕ) : ℤ) = x := by rw [hx]; push_cast; rfl
  have h1 :
      Run R (3*(R : ℤ)) (R-(d+1)-1)
        (frame (radius,R) (count,C) (down,x) (out,x+1))
        (frame (radius,R) (count,C) (down,x) (out,R)) := by
    checkFlight (frame (radius,R) (count,C) (down,x) (out,x+1))
  have h2 :
      Run R (3*(R : ℤ)) (R-(d+1))
        (frame (radius,R) (count,C) (down,x) (out,R))
        (frame (radius,R) (count,C) (down,x) (back,x)) := by
    checkFlight (frame (radius,R) (count,C) (down,x) (back,R))
  have h3 :
      Run R (3*(R : ℤ)) 1
        (frame (radius,R) (count,C) (down,x) (back,x))
        (frame (radius,R) (count,C) (downLeft,d) (check,d)) := by
    checkFlight (frame (radius,R) (count,C) (downLeft,x) (check,x))
  have h4 :
      Run R (3*(R : ℤ)) 1
        (frame (radius,R) (count,C) (downLeft,d) (check,d)) (clockFrame R C d) := by
    by_cases hd0 : d = 0
    · subst d
      simp only [clockFrame, Nat.cast_zero]
      checkFlight (frame (radius,R) (count,C) (down,0) (seekCount,0))
    · simp only [clockFrame, if_neg hd0]
      checkFlight (frame (radius,R) (count,C) (down,d) (out,d))
  have h := (((h1.trans h2).trans h3).trans h4).cast_time
    (show R-(d+1)-1 + (R-(d+1)) + 1 + 1 = 2*(R-(d+1))+1 by omega)
  simpa only [clockFrame, Nat.succ_ne_zero, if_false, hxCast] using h

/-- The ten flights after the last decrement double the count and triple the radius. -/
theorem resize (R C q k : ℕ) (hC : 3 ≤ C) (hR : 2*C ≤ R)
    (hq : C = 3*q) (hk : R = 2*k) :
    Run R (3*(R : ℤ)) (6*R+6*C)
      (clockFrame R C 0) (clockFrame (3*R) (2*C) (2*C)) := by
  have hiC : (3 : ℤ) ≤ C := by exact_mod_cast hC
  have hiR : (2 : ℤ)*(C : ℤ) ≤ R := by exact_mod_cast hR
  have hiq : (C : ℤ) = 3*(q : ℤ) := by exact_mod_cast hq
  have hik : (R : ℤ) = 2*(k : ℤ) := by exact_mod_cast hk
  have h1 : Run R (3*(R : ℤ)) (C-1)
      (frame (radius,R) (count,C) (down,0) (seekCount,1))
      (frame (radius,R) (count,C) (down,0) (seekCount,C)) := by
    checkFlight (frame (radius,R) (count,C) (down,0) (seekCount,1))
  have h2 : Run R (3*(R : ℤ)) (q)
      (frame (radius,R) (count,C) (down,0) (seekCount,C))
      (frame (radius,R) (countMoving,(C : ℤ)+q) (down,0) (countLeft,0)) := by
    checkFlight (frame (radius,R) (countMoving,C) (down,0) (countLeft,C))
  have h3 : Run R (3*(R : ℤ)) (2*q)
      (frame (radius,R) (countMoving,(C : ℤ)+q) (down,0) (countLeft,0))
      (frame (radius,R) (countMoving,2*(C : ℤ)) (down,0) (countRight,2*(C : ℤ))) := by
    checkFlight (frame (radius,R) (countMoving,(C : ℤ)+q) (down,0) (countRight,0))
  have h4 : Run R (3*(R : ℤ)) (2*C)
      (frame (radius,R) (countMoving,2*(C : ℤ)) (down,0) (countRight,2*(C : ℤ)))
      (frame (radius,R) (count,2*(C : ℤ)) (down,0) (afterCount,0)) := by
    checkFlight (frame (radius,R) (count,2*(C : ℤ)) (down,0) (afterCount,2*(C : ℤ)))
  have h5 : Run R (3*(R : ℤ)) (R)
      (frame (radius,R) (count,2*(C : ℤ)) (down,0) (afterCount,0))
      (frame (radius,R) (count,2*(C : ℤ)) (down,0) (seekRadius,R)) := by
    checkFlight (frame (radius,R) (count,2*(C : ℤ)) (down,0) (seekRadius,0))
  have h6 : Run R (3*(R : ℤ)) (k)
      (frame (radius,R) (count,2*(C : ℤ)) (down,0) (seekRadius,R))
      (frame (radiusMoving,(R : ℤ)+k) (count,2*(C : ℤ)) (down,0) (radiusLeft,0)) := by
    checkFlight (frame (radiusMoving,R) (count,2*(C : ℤ)) (down,0) (radiusLeft,R))
  have h7 : Run R (3*(R : ℤ)) (3*k)
      (frame (radiusMoving,(R : ℤ)+k) (count,2*(C : ℤ)) (down,0) (radiusLeft,0))
      (frame (radiusMoving,3*(R : ℤ)) (count,2*(C : ℤ)) (down,0) (radiusRight,3*(R : ℤ))) := by
    checkFlight (frame (radiusMoving,(R : ℤ)+k) (count,2*(C : ℤ)) (down,0) (radiusRight,0))
  have h8 : Run R (3*(R : ℤ)) (3*R)
      (frame (radiusMoving,3*(R : ℤ)) (count,2*(C : ℤ)) (down,0) (radiusRight,3*(R : ℤ)))
      (frame (radius,3*(R : ℤ)) (count,2*(C : ℤ)) (down,0) (afterRadius,0)) := by
    checkFlight (frame (radius,3*(R : ℤ)) (count,2*(C : ℤ)) (down,0) (afterRadius,3*(R : ℤ)))
  have h9 : Run R (3*(R : ℤ)) (2*C)
      (frame (radius,3*(R : ℤ)) (count,2*(C : ℤ)) (down,0) (afterRadius,0))
      (frame (radius,3*(R : ℤ)) (count,2*(C : ℤ)) (downRight,2*(C : ℤ)) (reload,2*(C : ℤ))) := by
    checkFlight (frame (radius,3*(R : ℤ)) (count,2*(C : ℤ)) (downRight,0) (reload,0))
  have h10 : Run R (3*(R : ℤ)) (1)
      (frame (radius,3*(R : ℤ)) (count,2*(C : ℤ)) (downRight,2*(C : ℤ)) (reload,2*(C : ℤ)))
      (frame (radius,3*(R : ℤ)) (count,2*(C : ℤ)) (down,2*(C : ℤ)) (out,2*(C : ℤ)+1)) := by
    checkFlight (frame (radius,3*(R : ℤ)) (count,2*(C : ℤ)) (down,2*(C : ℤ)) (out,2*(C : ℤ)))
  have h := (((((((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).trans h7).trans h8).trans h9).trans h10).cast_time
    (show (C-1)+q+2*q+2*C+R+k+3*k+3*R+2*C+1 = 6*R+6*C by omega)
  have hne : 2*C ≠ 0 := by omega
  simpa [clockFrame, hne, Nat.cast_mul] using h

end Mo283819
