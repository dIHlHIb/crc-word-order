module miter(input [95:0] data,input [15:0] crc,output ok);
 wire [3:0] tag; wire [95:0] out;
 order_tag e(data,tag); restore d({data[72 +: 24], data[48 +: 24], data[0 +: 24], data[24 +: 24]},crc,tag,out);
 assign ok = (out == data);
endmodule
