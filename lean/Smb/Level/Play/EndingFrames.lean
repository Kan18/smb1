import Smb.Level.Play.EndingFrame0
import Smb.Level.Play.EndingFrame1
import Smb.Level.Play.EndingFrame2
import Smb.Level.Play.EndingFrame3
import Smb.Level.Play.EndingFrame4
import Smb.Level.Play.EndingFrame5
import Smb.Level.Play.EndingFramePlain
import Smb.Level.Play.EndingStep

/-! # The checks of the ending's frames, together -/
namespace Smb.Level.Play

theorem ending_checked : Checked where
  kind k d := by
    match k, d with
    | 0, .early => exact early_frame0
    | 0, .digit => exact digit_frame0
    | 0, .points => exact points_frame0
    | 0, .top => exact top_frame0
    | 0, .raise => exact raise_frame0
    | 0, .last => exact last_frame0
    | 0, .wait => exact wait_frame0
    | 1, .early => exact early_frame1
    | 1, .digit => exact digit_frame1
    | 1, .points => exact points_frame1
    | 1, .top => exact top_frame1
    | 1, .raise => exact raise_frame1
    | 1, .last => exact last_frame1
    | 1, .wait => exact wait_frame1
    | 2, .early => exact early_frame2
    | 2, .digit => exact digit_frame2
    | 2, .points => exact points_frame2
    | 2, .top => exact top_frame2
    | 2, .raise => exact raise_frame2
    | 2, .last => exact last_frame2
    | 2, .wait => exact wait_frame2
    | 3, .early => exact early_frame3
    | 3, .digit => exact digit_frame3
    | 3, .points => exact points_frame3
    | 3, .top => exact top_frame3
    | 3, .raise => exact raise_frame3
    | 3, .last => exact last_frame3
    | 3, .wait => exact wait_frame3
    | 4, .early => exact early_frame4
    | 4, .digit => exact digit_frame4
    | 4, .points => exact points_frame4
    | 4, .top => exact top_frame4
    | 4, .raise => exact raise_frame4
    | 4, .last => exact last_frame4
    | 4, .wait => exact wait_frame4
    | 5, .early => exact early_frame5
    | 5, .digit => exact digit_frame5
    | 5, .points => exact points_frame5
    | 5, .top => exact top_frame5
    | 5, .raise => exact raise_frame5
    | 5, .last => exact last_frame5
    | 5, .wait => exact wait_frame5
  kindStart k d := by
    have := List.all_eq_true.1 kind_start k (List.mem_finRange k)
    exact List.all_eq_true.1 this d (by cases d <;> decide)
  early := plain_frame
  earlyS := plain_start
  idle := idle_frame
  idleS := idle_start
  after := ⟨_, after_frame⟩
  afterS := after_start

end Smb.Level.Play
