// Reference 96-bit synthetic frame: lane 0 is the low 24 bits of 'words' and
// its MSB arrives first. Full generator 0x10117, zero initial/final XOR.
module frame_crc(input [95:0] words, output [15:0] crc);
  wire [15:0] state [0:96];
  assign state[0] = 16'b0;
  genvar t;
  generate for (t = 0; t < 96; t = t + 1) begin: step
    localparam integer wire_bit = 24 * (t / 24) + 23 - (t % 24);
    wire feedback = state[t][15] ^ words[wire_bit];
    assign state[t+1] = {state[t][14:0], 1'b0} ^ ({16{feedback}} & 16'h0117);
  end endgenerate
  assign crc = state[96];
endmodule
